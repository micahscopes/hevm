# hevm
hevm is an implementation of the Ethereum virtual machine (EVM) made for
symbolic execution, equivalence checking, and (symbolic) unit testing of smart
contracts. `hevm` can symbolically execute smart contracts, perform symbolic
equivalence testing, and run arbitrary EVM code. In particular, it can run
[Forge](https://book.getfoundry.sh/forge/writing-tests) test suites in a
symbolic way, thereby being much more thorough than fuzz testing.

## Documentation & Support
User facing documentation can be found in the [hevm book](https://hevm.dev/).
We have a public matrix chat room
[here](https://matrix.to/#/%23hevm%3Amatrix.org).

## Installing via Static Binaries
Static binaries for x86 linux and macos are available for each
[release](https://github.com/argotorg/hevm/releases). These binaries expect to have `z3` installed.
You can install `z3` via your package manager, such as `apt install z3` on Ubuntu,
or `brew install z3` on macOS.

## Quick User Guide for a Forge Project
For a Forge project, you can run:
```bash
cd my-forge-project
forge clean
forge build --ast
hevm test --prefix test # will symbolically execute all tests prefixed with "test"
```

For a more comprehensive guide on how to use hevm for a Forge project, see our [Forge
std-test tutorial](https://hevm.dev/std-test-tutorial.html)

## Installing via nix
hevm nix package is available in
[nixpkgs](https://search.nixos.org/packages?channel=unstable&show=haskellPackages.hevm),
and can be installed via:
- flakes: `nix profile install nixpkgs#haskellPackages.hevm`
- legacy: `nix-env -iA haskellPackages.hevm`

hevm flake can be installed directly from the `main` branch of this repo via the following command:
```plain
nix profile install github:argotorg/hevm
```

## Development
We use `nix` to manage project dependencies. To start hacking on hevm you should first [install
nix](https://nixos.org/download.html).

Once nix is installed you can run `nix develop` from the repo root to enter a development shell
containing all required dev dependencies.

Once in the shell you can use the usual `cabal` commands to build and test hevm:
```plain
$ cabal run hevm -- test --root myproject # run the cli
$ cabal run test                          # run the tests
$ cabal repl test                         # enter the repl for the test.sh
$ cabal run ethereum-tests                # run the ethereum standard tests

# run the cli binary with profiling enabled
$ cabal run --enable-profiling hevm -- <CLI SUBCOMMAND> +RTS -s -p -RTS
```

## History
`hevm` was originally developed as part of the
[dapptools](https://github.com/dapphub/dapptools/) project, and was forked to
this repo by the formal methods team at the Ethereum Foundation in August 2022.


### Experimental frame transactions

A concrete caller opts in by supplying a transaction frame context. Ordinary
transactions retain their usual gas deposit and nonce handling. In a frame,
`APPROVE` records approval in the transaction substate. The host supplies
the prior approval, the sender in transaction parameter 2 and the maximum
escrow. A reverted call restores approval with the other substate fields.

For the [mixed signature fixture](https://github.com/ethereum/EIPs/blob/ee55b43689c992616afdf5c4f83bf369ebd63d88/assets/eip-8141/mixed-signatures.json),
`EVM.FrameProofs.resolveWideProofs` takes an unkeyed RLP envelope and a
leanSPHINCS verifier. It derives the 40-byte digest, verifies secp256k1 and
checks the second proof through the supplied verifier. The companion
`frameBudget` decodes frame metadata and computes escrow and gas price
from the envelope and block fees. Given final frame receipt charges and the
refund counter, `settleFrames` computes payer gas, block gas, burn, tip and
refund. `applyFrameSettlement` consumes the approved escrow once and credits
the payer and block beneficiary. The host handles admission and scheduling.

The concrete tests can run the Solidity verifier and the same four compiled
query contracts as FeVM. Set `sphincs` to the ethereum/lean-sphincs checkout
at 27c690a and `fevm` to the FeVM checkout at aa3648c. The generator checks
both upstream Solidity file digests before relaxing the exact compiler
pragma for local Solidity 0.8.x builds.

```sh
curl -fsSL https://raw.githubusercontent.com/ethereum/EIPs/ee55b43689c992616afdf5c4f83bf369ebd63d88/assets/eip-8141/mixed-signatures.json -o mixed-signatures.json
for n in 8141 8250; do
    curl -fsSL "https://raw.githubusercontent.com/ethereum/EIPs/3930777c446a076a55a6c792e18e6db9c5dfd8a6/assets/eip-$n/transaction-hash-vectors.json" -o "$n.json"
done
tools/frame-wide-vectors 8141.json 8250.json > wide.txt
export HEVM_WIDE_VECTORS="$PWD/wide.txt"
tools/frame-sphincs-vectors "$sphincs" > sphincs.txt
tools/frame-mixed-vector mixed-signatures.json "$fevm" > mixed.txt
export HEVM_SPHINCS_VECTORS="$PWD/sphincs.txt"
export HEVM_MIXED_VECTOR="$PWD/mixed.txt"
cabal test hevm:test:test --test-options='-p /frame/' --test-show-details=direct
```

The 18 signing cases include nonce keys in the digest. The host does not enforce keyed nonces.
Without the environment variables the external fixture checks are omitted.

To check transaction validity and fees, generate the Bogota fixtures with
[execution-specs](https://github.com/ethereum/execution-specs/tree/0e5e8db25af8371453444d6c8778966a47d219b0).
The transaction checks compare 78 admission decisions. For accepted envelopes
they also check the sender, intrinsic gas and transaction hash. They do not
compare rejection categories.

```sh
tools/frame-transaction-vectors "$fixtures/transaction_tests/for_bogota/bogota/eip8141_frame_transactions" > transactions.txt
export HEVM_TRANSACTION_VECTORS="$PWD/transactions.txt"
```

For the fee cases generate all of `test_fee_budget.py`. The extractor checks the six file
digests. The tests check payment eligibility in 28 cases and use the 22
successful cases' frame receipts to compute the gas and final balances.
One funded case fails later in execution, outside this fee check.

```sh
tools/frame-fee-vectors "$fixtures/state_tests/for_bogota/bogota/eip8141_frame_transactions/fee_budget" > fee.txt
export HEVM_FEE_VECTORS="$PWD/fee.txt"
cabal test hevm:test:test --test-options='-p /resolution/' --test-show-details=direct
```
