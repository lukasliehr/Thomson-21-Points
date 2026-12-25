# Continuing the N=21 project

Read [HANDOFF.md](HANDOFF.md) first, then [PROOF.md](PROOF.md). The computer-assisted proof is complete (25 December 2026). Open are an independent review and a Lean verification, see [LEAN.md](LEAN.md).

Lukas wanted a small rigorous computer-assisted proof, with a target of less than one day of computation on Worldstream. The proof itself does not use Lean. Do any compilation on Worldstream via `ssh worldstream` in a project-specific scratch directory.

Keep proposed numerical results separate from checked statements. `bash check.sh` runs all checks, see [VERIFY.md](VERIFY.md). For a quick read-only check, use `python3 -B handoff/check_inputs.py`. Files listed in a checksum file are inputs of replays: do not change them without a new replay.
