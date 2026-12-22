## The editorial desk

Run in the manuscript directory with Python 3.13 on macOS or Linux. The desk uses only the standard library. The journal's escrow file is `whos-on-first.pdf`. In this demonstration publication means making a fresh local copy. The desk performs no network operations.

```sh
python3.13 Desk.py --signal --output appearance.pdf
cmp whos-on-first.pdf appearance.pdf
```

The signal releases the escrowed paper at tick zero without consulting the referees. The destination must be an unused, visible `.pdf` filename in the current directory. Omit `--output` to inspect a decision without creating a file.

Without a signal the desk reads one simulated report per line of standard input, starting at tick one. Supply `none`, `necessary` or `dispensable`. These markers stand in for already classified reports. The desk performs no proof search or verification in ZFC.

```sh
printf 'none\nnecessary\n' | python3.13 Desk.py --output delayed.pdf
cmp whos-on-first.pdf delayed.pdf
printf 'dispensable\nnecessary\n' | python3.13 Desk.py
printf 'none\nnone\n' | python3.13 Desk.py
```

The first decisive report ends the run. The three examples release at tick two, impose a permanent hold at tick one, and leave the case pending after two ticks. Silence never warrants a hold. End of input on a pending case returns exit status 3. Terminal decisions return 0 and input or file errors return 2. Each invocation starts a separate case.

### Finite checks

```sh
python3.13 DeskChecks.py > observed.txt
diff -u DeskExpected.txt observed.txt
```

The checks cover every stream through eight ticks with and without a signal, and verify that no further report is requested after a decision. The Python checks also explore a larger Boolean model. In their output, `R` denotes the fallback release bit, called `F` in Section 9. The paper uses `R` for the opposite claim that the direct request was necessary. A pending prefix alone does not settle the fallback bit.

The checks compare all 27 interventions on the three Boolean variables in each of four contexts. They test both the direct request and the fallback bit as candidate causes, allowing unrestricted factual holds, including holds on the new relay. Section 9 and the Lean model keep the fallback fixed and consider only the direct request as a candidate action.

The file tests use a temporary byte fixture under the working directory. The two `cmp` commands above check the actual manuscript. These tests make no assertion about the existence or nonexistence of a proof.
