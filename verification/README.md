# Executable BLINCS-128 v2

This directory extends the Servil proofs for the 2026-12-10-r2 wire format. The Lean sources at the [paper revision](https://github.com/servil-software-factory/blincs-paper/tree/196261e6a4633b43a2255c387f21d16375d6c47f/lean) are fetched separately because this branch starts from an older mirror.

Run from this directory with Git, Bash, Python 3 and elan installed.

```sh
bash tools/fetch.sh
bash tools/check.sh
```

The official Lean 4.36.0 kernel checks all 13 active upstream modules and the new files, including the definitions in [BlincsHash](src/BlincsHash.lean). The driver checks the axiom reports and replays the root with leanchecker. Leap can be used to iterate on proofs. Its output is excluded from the official build.

[Blincs](src/Blincs.lean) defines the executable key, signer and Boolean verifier. The verifier is equivalent to the paper predicate on every input. Honest signatures are accepted for every seed pair, salt input and message shorter than 2^64 bytes. The bounded multi-user theorem is an inequality with primitive-dependent terms. It does not establish a numerical security level. Checking the short and tree hash definitions against BLAKE3, entropy, implementation correspondence, side channels and deployment conditions requires separate evidence. This is a research reference with explicit coins and no constant-time claim. Never supply operational keys.
