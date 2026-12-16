# Continuing the N=21 project

Read [HANDOFF.md](HANDOFF.md) before resuming the mathematics. [ADVANCE.md](ADVANCE.md) is the current reduction. Global optimality is open.

Lukas wants a small rigorous computer-assisted proof, with a target of less than one day of computation on Worldstream. This project does not require Lean. Do any compilation on Worldstream via `ssh worldstream` in a project-specific scratch directory. The handoff includes a tested transfer and verification workflow.

Keep proposed numerical results separate from checked exclusions. The current full reduction starts at `advance/replay.sh`. For a quick read-only check, use `python3 -B handoff/check_inputs.py`.
