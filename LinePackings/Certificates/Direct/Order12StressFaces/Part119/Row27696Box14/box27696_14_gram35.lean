module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box14.Bounds

/-! # Gram checks for row 27696 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27696_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram19_right.bind (run row27696Orientation.signs 7 0x63b9a3b8b37663b9b3767386a8b7))).map Grid.toRows)
private def box27696_14_gram35_run0 : Option (Grid 12) := box27696_14_gram35_run0Rows.map Grid.ofRows
private theorem box27696_14_gram35_run0_eq : (box27696_14_gram19_right.bind (run row27696Orientation.signs 7 0x63b9a3b8b37663b9b3767386a8b7)) = box27696_14_gram35_run0 := by decide +kernel

private theorem box27696_14_gram35_run : box27696_14_gram19_right.bind (run row27696Orientation.signs 7 0x63b9a3b8b37663b9b3767386a8b7) = box27696_14_gram35_run0 :=
  box27696_14_gram35_run0_eq

private def box27696_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram35_run0 0 0 6 7 (46196566651278) false).map Grid.toRows)
private def box27696_14_gram35_left : Option (Grid 12) := box27696_14_gram35_leftRows.map Grid.ofRows
private theorem box27696_14_gram35_left_eq : splitChild? row27696Orientation.signs box27696_14_gram35_run0 0 0 6 7 (46196566651278) false = box27696_14_gram35_left := by decide +kernel

private def box27696_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram35_run0 0 0 6 7 (46196566651278) true).map Grid.toRows)
private def box27696_14_gram35_right : Option (Grid 12) := box27696_14_gram35_rightRows.map Grid.ofRows
private theorem box27696_14_gram35_right_eq : splitChild? row27696Orientation.signs box27696_14_gram35_run0 0 0 6 7 (46196566651278) true = box27696_14_gram35_right := by decide +kernel

private def box27696_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram35_left.bind (run row27696Orientation.signs 32 0x85ba63b984a7b576b3764376b176618571b4709475a39072a4b764b7b49085ba7396b083b5739763856375639072403163b9b3764376b1766185709464b773969763856390724031b49085ba63b97396b576b37643767194709475a3b193b083b573917397637563b0929072403163b97396b2967186b3764376618563b964b77396b37675a392a397638563916370b27062b490a49085baa0986397a0877396b0836083b573a2738073986397637563b092a09290727032403163977396b29632969876b576b37643769276a365709475a392a3976373b8a6b786b764b7a2b76497a3976397a68797b6b2967386b376b276927692a397637563))).map Grid.toRows)
private def box27696_14_gram36_run0 : Option (Grid 12) := box27696_14_gram36_run0Rows.map Grid.ofRows
private theorem box27696_14_gram36_run0_eq : (box27696_14_gram35_left.bind (run row27696Orientation.signs 32 0x85ba63b984a7b576b3764376b176618571b4709475a39072a4b764b7b49085ba7396b083b5739763856375639072403163b9b3764376b1766185709464b773969763856390724031b49085ba63b97396b576b37643767194709475a3b193b083b573917397637563b0929072403163b97396b2967186b3764376618563b964b77396b37675a392a397638563916370b27062b490a49085baa0986397a0877396b0836083b573a2738073986397637563b092a09290727032403163977396b29632969876b576b37643769276a365709475a392a3976373b8a6b786b764b7a2b76497a3976397a68797b6b2967386b376b276927692a397637563)) = box27696_14_gram36_run0 := by decide +kernel

private def box27696_14_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram36_run0.bind (run row27696Orientation.signs 32 0x85ba63b984a7b576b3764376b176618571b4709475a39072a4b764b7b49085ba7396b083b5739763856375639072403163b9b3764376b1766185709464b773969763856390724031b49085ba63b97396b576b37643767194709475a3b193b083b573917397637563b0929072403163b97396b2967186b3764376618563b964b77396b37675a392a397638563916370b27062b490a49085baa0986397a0877396b0836083b573a2738073986397637563b092a092907270324031))).map Grid.toRows)
private def box27696_14_gram36_run32 : Option (Grid 12) := box27696_14_gram36_run32Rows.map Grid.ofRows
private theorem box27696_14_gram36_run32_eq : (box27696_14_gram36_run0.bind (run row27696Orientation.signs 32 0x85ba63b984a7b576b3764376b176618571b4709475a39072a4b764b7b49085ba7396b083b5739763856375639072403163b9b3764376b1766185709464b773969763856390724031b49085ba63b97396b576b37643767194709475a3b193b083b573917397637563b0929072403163b97396b2967186b3764376618563b964b77396b37675a392a397638563916370b27062b490a49085baa0986397a0877396b0836083b573a2738073986397637563b092a092907270324031)) = box27696_14_gram36_run32 := by decide +kernel

private def box27696_14_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram36_run32.bind (run row27696Orientation.signs 32 0x85ba63b984a7b576b3764376b176618571b4709475a39072a4b764b7b49085ba7396b083b5739763856375639072403163b9b3764376b1766185709464b773969763856390724031b49085ba63b97396b576b37643767194709475a3b193b083b573917397637563b0929072403163b97396b2967186b3764376))).map Grid.toRows)
private def box27696_14_gram36_run64 : Option (Grid 12) := box27696_14_gram36_run64Rows.map Grid.ofRows
private theorem box27696_14_gram36_run64_eq : (box27696_14_gram36_run32.bind (run row27696Orientation.signs 32 0x85ba63b984a7b576b3764376b176618571b4709475a39072a4b764b7b49085ba7396b083b5739763856375639072403163b9b3764376b1766185709464b773969763856390724031b49085ba63b97396b576b37643767194709475a3b193b083b573917397637563b0929072403163b97396b2967186b3764376)) = box27696_14_gram36_run64 := by decide +kernel

private def box27696_14_gram36_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram36_run64.bind (run row27696Orientation.signs 29 0x85ba63b984a7b576b3764376b176618571b4709475a39072a4b764b7b49085ba7396b083b5739763856375639072403163b9b3764376b1766185))).map Grid.toRows)
private def box27696_14_gram36_run96 : Option (Grid 12) := box27696_14_gram36_run96Rows.map Grid.ofRows
private theorem box27696_14_gram36_run96_eq : (box27696_14_gram36_run64.bind (run row27696Orientation.signs 29 0x85ba63b984a7b576b3764376b176618571b4709475a39072a4b764b7b49085ba7396b083b5739763856375639072403163b9b3764376b1766185)) = box27696_14_gram36_run96 := by decide +kernel

private theorem box27696_14_gram36_run : box27696_14_gram35_left.bind (run row27696Orientation.signs 125 0x85ba63b984a7b576b3764376b176618571b4709475a39072a4b764b7b49085ba7396b083b5739763856375639072403163b9b3764376b1766185709464b773969763856390724031b49085ba63b97396b576b37643767194709475a3b193b083b573917397637563b0929072403163b97396b2967186b3764376618563b964b77396b37675a392a397638563916370b27062b490a49085baa0986397a0877396b0836083b573a2738073986397637563b092a09290727032403163977396b29632969876b576b37643769276a365709475a392a3976373b8a6b786b764b7a2b76497a3976397a68797b6b2967386b376b276927692a397637563) = box27696_14_gram36_run96 :=
  run_from_eq row27696Orientation.signs 32 93 0x85ba63b984a7b576b3764376b176618571b4709475a39072a4b764b7b49085ba7396b083b5739763856375639072403163b9b3764376b1766185709464b773969763856390724031b49085ba63b97396b576b37643767194709475a3b193b083b573917397637563b0929072403163b97396b2967186b3764376618563b964b77396b37675a392a397638563916370b27062b490a49085baa0986397a0877396b0836083b573a2738073986397637563b092a09290727032403163977396b29632969876b576b37643769276a365709475a392a3976373b8a6b786b764b7a2b76497a3976397a68797b6b2967386b376b276927692a397637563 box27696_14_gram36_run0_eq (run_from_eq row27696Orientation.signs 32 61 0x85ba63b984a7b576b3764376b176618571b4709475a39072a4b764b7b49085ba7396b083b5739763856375639072403163b9b3764376b1766185709464b773969763856390724031b49085ba63b97396b576b37643767194709475a3b193b083b573917397637563b0929072403163b97396b2967186b3764376618563b964b77396b37675a392a397638563916370b27062b490a49085baa0986397a0877396b0836083b573a2738073986397637563b092a092907270324031 box27696_14_gram36_run32_eq (run_from_eq row27696Orientation.signs 32 29 0x85ba63b984a7b576b3764376b176618571b4709475a39072a4b764b7b49085ba7396b083b5739763856375639072403163b9b3764376b1766185709464b773969763856390724031b49085ba63b97396b576b37643767194709475a3b193b083b573917397637563b0929072403163b97396b2967186b3764376 box27696_14_gram36_run64_eq (box27696_14_gram36_run96_eq)))

private def box27696_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram36_run96 0 0 7 11 (-78920254015737) false).map Grid.toRows)
private def box27696_14_gram36_left : Option (Grid 12) := box27696_14_gram36_leftRows.map Grid.ofRows
private theorem box27696_14_gram36_left_eq : splitChild? row27696Orientation.signs box27696_14_gram36_run96 0 0 7 11 (-78920254015737) false = box27696_14_gram36_left := by decide +kernel

private def box27696_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram36_run96 0 0 7 11 (-78920254015737) true).map Grid.toRows)
private def box27696_14_gram36_right : Option (Grid 12) := box27696_14_gram36_rightRows.map Grid.ofRows
private theorem box27696_14_gram36_right_eq : splitChild? row27696Orientation.signs box27696_14_gram36_run96 0 0 7 11 (-78920254015737) true = box27696_14_gram36_right := by decide +kernel

private def box27696_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram36_left.bind (run row27696Orientation.signs 32 0xb17661a57194b1939183a65398b15341a1b891b654864376b176817661a5719461849174b1939163648163b9a1b871b864b784a7b376b176817661a571949174b1939173a132b49063b973b8a4b7a2878296329671869876b37621766185a3659174b08398638563a653b092907292a0b49085ba63b9a3b873b871b8a098a8b798b7a6b786b782b78296b376b176618571b47094b184b5738563756390724031b490))).map Grid.toRows)
private def box27696_14_gram37_run0 : Option (Grid 12) := box27696_14_gram37_run0Rows.map Grid.ofRows
private theorem box27696_14_gram37_run0_eq : (box27696_14_gram36_left.bind (run row27696Orientation.signs 32 0xb17661a57194b1939183a65398b15341a1b891b654864376b176817661a5719461849174b1939163648163b9a1b871b864b784a7b376b176817661a571949174b1939173a132b49063b973b8a4b7a2878296329671869876b37621766185a3659174b08398638563a653b092907292a0b49085ba63b9a3b873b871b8a098a8b798b7a6b786b782b78296b376b176618571b47094b184b5738563756390724031b490)) = box27696_14_gram37_run0 := by decide +kernel

private def box27696_14_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram37_run0.bind (run row27696Orientation.signs 32 0xb17661a57194b1939183a65398b15341a1b891b654864376b176817661a5719461849174b1939163648163b9a1b871b864b784a7b376b176817661a571949174b1939173a132b49063b973b8a4b7a2878296329671869876b37621766185a3659174))).map Grid.toRows)
private def box27696_14_gram37_run32 : Option (Grid 12) := box27696_14_gram37_run32Rows.map Grid.ofRows
private theorem box27696_14_gram37_run32_eq : (box27696_14_gram37_run0.bind (run row27696Orientation.signs 32 0xb17661a57194b1939183a65398b15341a1b891b654864376b176817661a5719461849174b1939163648163b9a1b871b864b784a7b376b176817661a571949174b1939173a132b49063b973b8a4b7a2878296329671869876b37621766185a3659174)) = box27696_14_gram37_run32 := by decide +kernel

private def box27696_14_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram37_run32.bind (run row27696Orientation.signs 17 0xb17661a57194b1939183a65398b15341a1b891b654864376b176817661a571946184))).map Grid.toRows)
private def box27696_14_gram37_run64 : Option (Grid 12) := box27696_14_gram37_run64Rows.map Grid.ofRows
private theorem box27696_14_gram37_run64_eq : (box27696_14_gram37_run32.bind (run row27696Orientation.signs 17 0xb17661a57194b1939183a65398b15341a1b891b654864376b176817661a571946184)) = box27696_14_gram37_run64 := by decide +kernel

private theorem box27696_14_gram37_run : box27696_14_gram36_left.bind (run row27696Orientation.signs 81 0xb17661a57194b1939183a65398b15341a1b891b654864376b176817661a5719461849174b1939163648163b9a1b871b864b784a7b376b176817661a571949174b1939173a132b49063b973b8a4b7a2878296329671869876b37621766185a3659174b08398638563a653b092907292a0b49085ba63b9a3b873b871b8a098a8b798b7a6b786b782b78296b376b176618571b47094b184b5738563756390724031b490) = box27696_14_gram37_run64 :=
  run_from_eq row27696Orientation.signs 32 49 0xb17661a57194b1939183a65398b15341a1b891b654864376b176817661a5719461849174b1939163648163b9a1b871b864b784a7b376b176817661a571949174b1939173a132b49063b973b8a4b7a2878296329671869876b37621766185a3659174b08398638563a653b092907292a0b49085ba63b9a3b873b871b8a098a8b798b7a6b786b782b78296b376b176618571b47094b184b5738563756390724031b490 box27696_14_gram37_run0_eq (run_from_eq row27696Orientation.signs 32 17 0xb17661a57194b1939183a65398b15341a1b891b654864376b176817661a5719461849174b1939163648163b9a1b871b864b784a7b376b176817661a571949174b1939173a132b49063b973b8a4b7a2878296329671869876b37621766185a3659174 box27696_14_gram37_run32_eq (box27696_14_gram37_run64_eq))

def box27696_14_gram37 : Tree 12 := .close 81 0xb17661a57194b1939183a65398b15341a1b891b654864376b176817661a5719461849174b1939163648163b9a1b871b864b784a7b376b176817661a571949174b1939173a132b49063b973b8a4b7a2878296329671869876b37621766185a3659174b08398638563a653b092907292a0b49085ba63b9a3b873b871b8a098a8b798b7a6b786b782b78296b376b176618571b47094b184b5738563756390724031b490
private theorem box27696_14_gram37_checked : box27696_14_gram37.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram36_left = true :=
  Tree.checkToFrom_close_eq box27696_14_gram37_run (by decide +kernel)

private def box27696_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram36_right.bind (run row27696Orientation.signs 16 0x317661a571947693a193a9739163a653a3b873b8a8b7a6b763b7639797b6b376))).map Grid.toRows)
private def box27696_14_gram38_run0 : Option (Grid 12) := box27696_14_gram38_run0Rows.map Grid.ofRows
private theorem box27696_14_gram38_run0_eq : (box27696_14_gram36_right.bind (run row27696Orientation.signs 16 0x317661a571947693a193a9739163a653a3b873b8a8b7a6b763b7639797b6b376)) = box27696_14_gram38_run0 := by decide +kernel

private theorem box27696_14_gram38_run : box27696_14_gram36_right.bind (run row27696Orientation.signs 16 0x317661a571947693a193a9739163a653a3b873b8a8b7a6b763b7639797b6b376) = box27696_14_gram38_run0 :=
  box27696_14_gram38_run0_eq

def box27696_14_gram38 : Tree 12 := .close 16 0x317661a571947693a193a9739163a653a3b873b8a8b7a6b763b7639797b6b376
private theorem box27696_14_gram38_checked : box27696_14_gram38.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram36_right = true :=
  Tree.checkToFrom_close_eq box27696_14_gram38_run (by decide +kernel)

def box27696_14_gram36 : Tree 12 := .split 125 0x85ba63b984a7b576b3764376b176618571b4709475a39072a4b764b7b49085ba7396b083b5739763856375639072403163b9b3764376b1766185709464b773969763856390724031b49085ba63b97396b576b37643767194709475a3b193b083b573917397637563b0929072403163b97396b2967186b3764376618563b964b77396b37675a392a397638563916370b27062b490a49085baa0986397a0877396b0836083b573a2738073986397637563b092a09290727032403163977396b29632969876b576b37643769276a365709475a392a3976373b8a6b786b764b7a2b76497a3976397a68797b6b2967386b376b276927692a397637563 7 11 (-78920254015737) box27696_14_gram37 box27696_14_gram38
private theorem box27696_14_gram36_checked : box27696_14_gram36.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram35_left = true :=
  Tree.checkToFrom_split_eq box27696_14_gram36_run box27696_14_gram36_left_eq box27696_14_gram36_right_eq box27696_14_gram37_checked box27696_14_gram38_checked

private def box27696_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram35_right.bind (run row27696Orientation.signs 5 0x82bab296927692a397b6))).map Grid.toRows)
private def box27696_14_gram39_run0 : Option (Grid 12) := box27696_14_gram39_run0Rows.map Grid.ofRows
private theorem box27696_14_gram39_run0_eq : (box27696_14_gram35_right.bind (run row27696Orientation.signs 5 0x82bab296927692a397b6)) = box27696_14_gram39_run0 := by decide +kernel

private theorem box27696_14_gram39_run : box27696_14_gram35_right.bind (run row27696Orientation.signs 5 0x82bab296927692a397b6) = box27696_14_gram39_run0 :=
  box27696_14_gram39_run0_eq

private def box27696_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram39_run0 0 0 7 11 (-78920254015737) false).map Grid.toRows)
private def box27696_14_gram39_left : Option (Grid 12) := box27696_14_gram39_leftRows.map Grid.ofRows
private theorem box27696_14_gram39_left_eq : splitChild? row27696Orientation.signs box27696_14_gram39_run0 0 0 7 11 (-78920254015737) false = box27696_14_gram39_left := by decide +kernel

private def box27696_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram39_run0 0 0 7 11 (-78920254015737) true).map Grid.toRows)
private def box27696_14_gram39_right : Option (Grid 12) := box27696_14_gram39_rightRows.map Grid.ofRows
private theorem box27696_14_gram39_right_eq : splitChild? row27696Orientation.signs box27696_14_gram39_run0 0 0 7 11 (-78920254015737) true = box27696_14_gram39_right := by decide +kernel

private def box27696_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram39_left.bind (run row27696Orientation.signs 5 0xa3b873b8a8b786b7b376))).map Grid.toRows)
private def box27696_14_gram40_run0 : Option (Grid 12) := box27696_14_gram40_run0Rows.map Grid.ofRows
private theorem box27696_14_gram40_run0_eq : (box27696_14_gram39_left.bind (run row27696Orientation.signs 5 0xa3b873b8a8b786b7b376)) = box27696_14_gram40_run0 := by decide +kernel

private theorem box27696_14_gram40_run : box27696_14_gram39_left.bind (run row27696Orientation.signs 5 0xa3b873b8a8b786b7b376) = box27696_14_gram40_run0 :=
  box27696_14_gram40_run0_eq

private def box27696_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram40_run0 0 0 6 7 (54356664000116) false).map Grid.toRows)
private def box27696_14_gram40_left : Option (Grid 12) := box27696_14_gram40_leftRows.map Grid.ofRows
private theorem box27696_14_gram40_left_eq : splitChild? row27696Orientation.signs box27696_14_gram40_run0 0 0 6 7 (54356664000116) false = box27696_14_gram40_left := by decide +kernel

private def box27696_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram40_run0 0 0 6 7 (54356664000116) true).map Grid.toRows)
private def box27696_14_gram40_right : Option (Grid 12) := box27696_14_gram40_rightRows.map Grid.ofRows
private theorem box27696_14_gram40_right_eq : splitChild? row27696Orientation.signs box27696_14_gram40_run0 0 0 6 7 (54356664000116) true = box27696_14_gram40_right := by decide +kernel

private def box27696_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram40_left.bind (run row27696Orientation.signs 32 0x7196718661a59174a1b861b77186b176817661a57194b1939173a1b87186b176817661a571949174b1939173a1b87186b176817661a571949174a193b1739173a9b673867186b376b1766185a3657194917385baa6b786b7639797b67386b57675a385637563))).map Grid.toRows)
private def box27696_14_gram41_run0 : Option (Grid 12) := box27696_14_gram41_run0Rows.map Grid.ofRows
private theorem box27696_14_gram41_run0_eq : (box27696_14_gram40_left.bind (run row27696Orientation.signs 32 0x7196718661a59174a1b861b77186b176817661a57194b1939173a1b87186b176817661a571949174b1939173a1b87186b176817661a571949174a193b1739173a9b673867186b376b1766185a3657194917385baa6b786b7639797b67386b57675a385637563)) = box27696_14_gram41_run0 := by decide +kernel

private def box27696_14_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram41_run0.bind (run row27696Orientation.signs 19 0x7196718661a59174a1b861b77186b176817661a57194b1939173a1b87186b176817661a57194))).map Grid.toRows)
private def box27696_14_gram41_run32 : Option (Grid 12) := box27696_14_gram41_run32Rows.map Grid.ofRows
private theorem box27696_14_gram41_run32_eq : (box27696_14_gram41_run0.bind (run row27696Orientation.signs 19 0x7196718661a59174a1b861b77186b176817661a57194b1939173a1b87186b176817661a57194)) = box27696_14_gram41_run32 := by decide +kernel

private theorem box27696_14_gram41_run : box27696_14_gram40_left.bind (run row27696Orientation.signs 51 0x7196718661a59174a1b861b77186b176817661a57194b1939173a1b87186b176817661a571949174b1939173a1b87186b176817661a571949174a193b1739173a9b673867186b376b1766185a3657194917385baa6b786b7639797b67386b57675a385637563) = box27696_14_gram41_run32 :=
  run_from_eq row27696Orientation.signs 32 19 0x7196718661a59174a1b861b77186b176817661a57194b1939173a1b87186b176817661a571949174b1939173a1b87186b176817661a571949174a193b1739173a9b673867186b376b1766185a3657194917385baa6b786b7639797b67386b57675a385637563 box27696_14_gram41_run0_eq (box27696_14_gram41_run32_eq)

def box27696_14_gram41 : Tree 12 := .close 51 0x7196718661a59174a1b861b77186b176817661a57194b1939173a1b87186b176817661a571949174b1939173a1b87186b176817661a571949174a193b1739173a9b673867186b376b1766185a3657194917385baa6b786b7639797b67386b57675a385637563
private theorem box27696_14_gram41_checked : box27696_14_gram41.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram40_left = true :=
  Tree.checkToFrom_close_eq box27696_14_gram41_run (by decide +kernel)

private def box27696_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram40_right.bind (run row27696Orientation.signs 2 0xa9b6a6b7))).map Grid.toRows)
private def box27696_14_gram42_run0 : Option (Grid 12) := box27696_14_gram42_run0Rows.map Grid.ofRows
private theorem box27696_14_gram42_run0_eq : (box27696_14_gram40_right.bind (run row27696Orientation.signs 2 0xa9b6a6b7)) = box27696_14_gram42_run0 := by decide +kernel

private theorem box27696_14_gram42_run : box27696_14_gram40_right.bind (run row27696Orientation.signs 2 0xa9b6a6b7) = box27696_14_gram42_run0 :=
  box27696_14_gram42_run0_eq

private def box27696_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram42_run0 0 0 7 11 (-83824642221951) false).map Grid.toRows)
private def box27696_14_gram42_left : Option (Grid 12) := box27696_14_gram42_leftRows.map Grid.ofRows
private theorem box27696_14_gram42_left_eq : splitChild? row27696Orientation.signs box27696_14_gram42_run0 0 0 7 11 (-83824642221951) false = box27696_14_gram42_left := by decide +kernel

private def box27696_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram42_run0 0 0 7 11 (-83824642221951) true).map Grid.toRows)
private def box27696_14_gram42_right : Option (Grid 12) := box27696_14_gram42_rightRows.map Grid.ofRows
private theorem box27696_14_gram42_right_eq : splitChild? row27696Orientation.signs box27696_14_gram42_run0 0 0 7 11 (-83824642221951) true = box27696_14_gram42_right := by decide +kernel

private def box27696_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram42_left.bind (run row27696Orientation.signs 17 0x71969176618571949174856371869176618585bab5a671949173a8b7a6b786b797b6))).map Grid.toRows)
private def box27696_14_gram43_run0 : Option (Grid 12) := box27696_14_gram43_run0Rows.map Grid.ofRows
private theorem box27696_14_gram43_run0_eq : (box27696_14_gram42_left.bind (run row27696Orientation.signs 17 0x71969176618571949174856371869176618585bab5a671949173a8b7a6b786b797b6)) = box27696_14_gram43_run0 := by decide +kernel

private theorem box27696_14_gram43_run : box27696_14_gram42_left.bind (run row27696Orientation.signs 17 0x71969176618571949174856371869176618585bab5a671949173a8b7a6b786b797b6) = box27696_14_gram43_run0 :=
  box27696_14_gram43_run0_eq

def box27696_14_gram43 : Tree 12 := .close 17 0x71969176618571949174856371869176618585bab5a671949173a8b7a6b786b797b6
private theorem box27696_14_gram43_checked : box27696_14_gram43.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram42_left = true :=
  Tree.checkToFrom_close_eq box27696_14_gram43_run (by decide +kernel)

private def box27696_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram42_right.bind (run row27696Orientation.signs 28 0x7196718661a5a1959174a18795b67186b57661857194917385ba75bab5a67386718661a5a1939183a3b8a8b798b7a6b786b7a397639797b6))).map Grid.toRows)
private def box27696_14_gram44_run0 : Option (Grid 12) := box27696_14_gram44_run0Rows.map Grid.ofRows
private theorem box27696_14_gram44_run0_eq : (box27696_14_gram42_right.bind (run row27696Orientation.signs 28 0x7196718661a5a1959174a18795b67186b57661857194917385ba75bab5a67386718661a5a1939183a3b8a8b798b7a6b786b7a397639797b6)) = box27696_14_gram44_run0 := by decide +kernel

private theorem box27696_14_gram44_run : box27696_14_gram42_right.bind (run row27696Orientation.signs 28 0x7196718661a5a1959174a18795b67186b57661857194917385ba75bab5a67386718661a5a1939183a3b8a8b798b7a6b786b7a397639797b6) = box27696_14_gram44_run0 :=
  box27696_14_gram44_run0_eq

def box27696_14_gram44 : Tree 12 := .close 28 0x7196718661a5a1959174a18795b67186b57661857194917385ba75bab5a67386718661a5a1939183a3b8a8b798b7a6b786b7a397639797b6
private theorem box27696_14_gram44_checked : box27696_14_gram44.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram42_right = true :=
  Tree.checkToFrom_close_eq box27696_14_gram44_run (by decide +kernel)

def box27696_14_gram42 : Tree 12 := .split 2 0xa9b6a6b7 7 11 (-83824642221951) box27696_14_gram43 box27696_14_gram44
private theorem box27696_14_gram42_checked : box27696_14_gram42.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram40_right = true :=
  Tree.checkToFrom_split_eq box27696_14_gram42_run box27696_14_gram42_left_eq box27696_14_gram42_right_eq box27696_14_gram43_checked box27696_14_gram44_checked

def box27696_14_gram40 : Tree 12 := .split 5 0xa3b873b8a8b786b7b376 6 7 (54356664000116) box27696_14_gram41 box27696_14_gram42
private theorem box27696_14_gram40_checked : box27696_14_gram40.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram39_left = true :=
  Tree.checkToFrom_split_eq box27696_14_gram40_run box27696_14_gram40_left_eq box27696_14_gram40_right_eq box27696_14_gram41_checked box27696_14_gram42_checked

private def box27696_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram39_right.bind (run row27696Orientation.signs 32 0x85baa4b7b083b0724031b49075ba63b9a3b843a77396b296b576b376709475a392a3b0836083b573b0728072403175ba63b9a3b843a7a2877396b296b576b376709475a392a3a3b8a4b782b7b0977386b376927675ba63b9a4b873b8a8b786b784b7a2b797b6b576b376))).map Grid.toRows)
private def box27696_14_gram45_run0 : Option (Grid 12) := box27696_14_gram45_run0Rows.map Grid.ofRows
private theorem box27696_14_gram45_run0_eq : (box27696_14_gram39_right.bind (run row27696Orientation.signs 32 0x85baa4b7b083b0724031b49075ba63b9a3b843a77396b296b576b376709475a392a3b0836083b573b0728072403175ba63b9a3b843a7a2877396b296b576b376709475a392a3a3b8a4b782b7b0977386b376927675ba63b9a4b873b8a8b786b784b7a2b797b6b576b376)) = box27696_14_gram45_run0 := by decide +kernel

private def box27696_14_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram45_run0.bind (run row27696Orientation.signs 21 0x85baa4b7b083b0724031b49075ba63b9a3b843a77396b296b576b376709475a392a3b0836083b573b072))).map Grid.toRows)
private def box27696_14_gram45_run32 : Option (Grid 12) := box27696_14_gram45_run32Rows.map Grid.ofRows
private theorem box27696_14_gram45_run32_eq : (box27696_14_gram45_run0.bind (run row27696Orientation.signs 21 0x85baa4b7b083b0724031b49075ba63b9a3b843a77396b296b576b376709475a392a3b0836083b573b072)) = box27696_14_gram45_run32 := by decide +kernel

private theorem box27696_14_gram45_run : box27696_14_gram39_right.bind (run row27696Orientation.signs 53 0x85baa4b7b083b0724031b49075ba63b9a3b843a77396b296b576b376709475a392a3b0836083b573b0728072403175ba63b9a3b843a7a2877396b296b576b376709475a392a3a3b8a4b782b7b0977386b376927675ba63b9a4b873b8a8b786b784b7a2b797b6b576b376) = box27696_14_gram45_run32 :=
  run_from_eq row27696Orientation.signs 32 21 0x85baa4b7b083b0724031b49075ba63b9a3b843a77396b296b576b376709475a392a3b0836083b573b0728072403175ba63b9a3b843a7a2877396b296b576b376709475a392a3a3b8a4b782b7b0977386b376927675ba63b9a4b873b8a8b786b784b7a2b797b6b576b376 box27696_14_gram45_run0_eq (box27696_14_gram45_run32_eq)

private def box27696_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram45_run32 0 0 6 7 (54356664000116) false).map Grid.toRows)
private def box27696_14_gram45_left : Option (Grid 12) := box27696_14_gram45_leftRows.map Grid.ofRows
private theorem box27696_14_gram45_left_eq : splitChild? row27696Orientation.signs box27696_14_gram45_run32 0 0 6 7 (54356664000116) false = box27696_14_gram45_left := by decide +kernel

private def box27696_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram45_run32 0 0 6 7 (54356664000116) true).map Grid.toRows)
private def box27696_14_gram45_right : Option (Grid 12) := box27696_14_gram45_rightRows.map Grid.ofRows
private theorem box27696_14_gram45_right_eq : splitChild? row27696Orientation.signs box27696_14_gram45_run32 0 0 6 7 (54356664000116) true = box27696_14_gram45_right := by decide +kernel

private def box27696_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram45_left.bind (run row27696Orientation.signs 14 0x7631739661a57194a193a9739163a6b763b7639797b6739661859173))).map Grid.toRows)
private def box27696_14_gram46_run0 : Option (Grid 12) := box27696_14_gram46_run0Rows.map Grid.ofRows
private theorem box27696_14_gram46_run0_eq : (box27696_14_gram45_left.bind (run row27696Orientation.signs 14 0x7631739661a57194a193a9739163a6b763b7639797b6739661859173)) = box27696_14_gram46_run0 := by decide +kernel

private theorem box27696_14_gram46_run : box27696_14_gram45_left.bind (run row27696Orientation.signs 14 0x7631739661a57194a193a9739163a6b763b7639797b6739661859173) = box27696_14_gram46_run0 :=
  box27696_14_gram46_run0_eq

def box27696_14_gram46 : Tree 12 := .close 14 0x7631739661a57194a193a9739163a6b763b7639797b6739661859173
private theorem box27696_14_gram46_checked : box27696_14_gram46.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram45_left = true :=
  Tree.checkToFrom_close_eq box27696_14_gram46_run (by decide +kernel)

private def box27696_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram45_right.bind (run row27696Orientation.signs 32 0x1063607261a5709490a340b1b490a3b8a1b8a0b7b376b176817661a57194709490a3b193b0839173b0727062403163b9a1b8a0b743a773967186b376b176817661a571947094917490a3a1936083b1739173b07270624031a4b7a0b743a763977396b2967186b376927661857194709497a390a391836083a973b072807270624031b49085ba98b7a6b786b7a4b7a0b743a7a3976397a08797b67396b296b5769276b176b076709497a375a3608360727062b490))).map Grid.toRows)
private def box27696_14_gram47_run0 : Option (Grid 12) := box27696_14_gram47_run0Rows.map Grid.ofRows
private theorem box27696_14_gram47_run0_eq : (box27696_14_gram45_right.bind (run row27696Orientation.signs 32 0x1063607261a5709490a340b1b490a3b8a1b8a0b7b376b176817661a57194709490a3b193b0839173b0727062403163b9a1b8a0b743a773967186b376b176817661a571947094917490a3a1936083b1739173b07270624031a4b7a0b743a763977396b2967186b376927661857194709497a390a391836083a973b072807270624031b49085ba98b7a6b786b7a4b7a0b743a7a3976397a08797b67396b296b5769276b176b076709497a375a3608360727062b490)) = box27696_14_gram47_run0 := by decide +kernel

private def box27696_14_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram47_run0.bind (run row27696Orientation.signs 32 0x1063607261a5709490a340b1b490a3b8a1b8a0b7b376b176817661a57194709490a3b193b0839173b0727062403163b9a1b8a0b743a773967186b376b176817661a571947094917490a3a1936083b1739173b07270624031a4b7a0b743a763977396b2967186b376927661857194709497a390a3))).map Grid.toRows)
private def box27696_14_gram47_run32 : Option (Grid 12) := box27696_14_gram47_run32Rows.map Grid.ofRows
private theorem box27696_14_gram47_run32_eq : (box27696_14_gram47_run0.bind (run row27696Orientation.signs 32 0x1063607261a5709490a340b1b490a3b8a1b8a0b7b376b176817661a57194709490a3b193b0839173b0727062403163b9a1b8a0b743a773967186b376b176817661a571947094917490a3a1936083b1739173b07270624031a4b7a0b743a763977396b2967186b376927661857194709497a390a3)) = box27696_14_gram47_run32 := by decide +kernel

private def box27696_14_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram47_run32.bind (run row27696Orientation.signs 26 0x1063607261a5709490a340b1b490a3b8a1b8a0b7b376b176817661a57194709490a3b193b0839173b0727062403163b9a1b8a0b7))).map Grid.toRows)
private def box27696_14_gram47_run64 : Option (Grid 12) := box27696_14_gram47_run64Rows.map Grid.ofRows
private theorem box27696_14_gram47_run64_eq : (box27696_14_gram47_run32.bind (run row27696Orientation.signs 26 0x1063607261a5709490a340b1b490a3b8a1b8a0b7b376b176817661a57194709490a3b193b0839173b0727062403163b9a1b8a0b7)) = box27696_14_gram47_run64 := by decide +kernel

private theorem box27696_14_gram47_run : box27696_14_gram45_right.bind (run row27696Orientation.signs 90 0x1063607261a5709490a340b1b490a3b8a1b8a0b7b376b176817661a57194709490a3b193b0839173b0727062403163b9a1b8a0b743a773967186b376b176817661a571947094917490a3a1936083b1739173b07270624031a4b7a0b743a763977396b2967186b376927661857194709497a390a391836083a973b072807270624031b49085ba98b7a6b786b7a4b7a0b743a7a3976397a08797b67396b296b5769276b176b076709497a375a3608360727062b490) = box27696_14_gram47_run64 :=
  run_from_eq row27696Orientation.signs 32 58 0x1063607261a5709490a340b1b490a3b8a1b8a0b7b376b176817661a57194709490a3b193b0839173b0727062403163b9a1b8a0b743a773967186b376b176817661a571947094917490a3a1936083b1739173b07270624031a4b7a0b743a763977396b2967186b376927661857194709497a390a391836083a973b072807270624031b49085ba98b7a6b786b7a4b7a0b743a7a3976397a08797b67396b296b5769276b176b076709497a375a3608360727062b490 box27696_14_gram47_run0_eq (run_from_eq row27696Orientation.signs 32 26 0x1063607261a5709490a340b1b490a3b8a1b8a0b7b376b176817661a57194709490a3b193b0839173b0727062403163b9a1b8a0b743a773967186b376b176817661a571947094917490a3a1936083b1739173b07270624031a4b7a0b743a763977396b2967186b376927661857194709497a390a3 box27696_14_gram47_run32_eq (box27696_14_gram47_run64_eq))

def box27696_14_gram47 : Tree 12 := .close 90 0x1063607261a5709490a340b1b490a3b8a1b8a0b7b376b176817661a57194709490a3b193b0839173b0727062403163b9a1b8a0b743a773967186b376b176817661a571947094917490a3a1936083b1739173b07270624031a4b7a0b743a763977396b2967186b376927661857194709497a390a391836083a973b072807270624031b49085ba98b7a6b786b7a4b7a0b743a7a3976397a08797b67396b296b5769276b176b076709497a375a3608360727062b490
private theorem box27696_14_gram47_checked : box27696_14_gram47.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram45_right = true :=
  Tree.checkToFrom_close_eq box27696_14_gram47_run (by decide +kernel)

def box27696_14_gram45 : Tree 12 := .split 53 0x85baa4b7b083b0724031b49075ba63b9a3b843a77396b296b576b376709475a392a3b0836083b573b0728072403175ba63b9a3b843a7a2877396b296b576b376709475a392a3a3b8a4b782b7b0977386b376927675ba63b9a4b873b8a8b786b784b7a2b797b6b576b376 6 7 (54356664000116) box27696_14_gram46 box27696_14_gram47
private theorem box27696_14_gram45_checked : box27696_14_gram45.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram39_right = true :=
  Tree.checkToFrom_split_eq box27696_14_gram45_run box27696_14_gram45_left_eq box27696_14_gram45_right_eq box27696_14_gram46_checked box27696_14_gram47_checked

def box27696_14_gram39 : Tree 12 := .split 5 0x82bab296927692a397b6 7 11 (-78920254015737) box27696_14_gram40 box27696_14_gram45
private theorem box27696_14_gram39_checked : box27696_14_gram39.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram35_right = true :=
  Tree.checkToFrom_split_eq box27696_14_gram39_run box27696_14_gram39_left_eq box27696_14_gram39_right_eq box27696_14_gram40_checked box27696_14_gram45_checked

def box27696_14_gram35 : Tree 12 := .split 7 0x63b9a3b8b37663b9b3767386a8b7 6 7 (46196566651278) box27696_14_gram36 box27696_14_gram39
theorem box27696_14_gram35_checked : box27696_14_gram35.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram19_right = true :=
  Tree.checkToFrom_split_eq box27696_14_gram35_run box27696_14_gram35_left_eq box27696_14_gram35_right_eq box27696_14_gram36_checked box27696_14_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
