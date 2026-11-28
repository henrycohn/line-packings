module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box13.Bounds

/-! # Gram checks for row 30336 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30336_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram10_left.bind (run row30336Orientation.signs 10 0xba74a174ba94b971b471648771b491a471a4a974))).map Grid.toRows)
private def box30336_13_gram11_run0 : Option (Grid 12) := box30336_13_gram11_run0Rows.map Grid.ofRows
private theorem box30336_13_gram11_run0_eq : (box30336_13_gram10_left.bind (run row30336Orientation.signs 10 0xba74a174ba94b971b471648771b491a471a4a974)) = box30336_13_gram11_run0 := by decide +kernel

private theorem box30336_13_gram11_run : box30336_13_gram10_left.bind (run row30336Orientation.signs 10 0xba74a174ba94b971b471648771b491a471a4a974) = box30336_13_gram11_run0 :=
  box30336_13_gram11_run0_eq

private def box30336_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram11_run0 0 0 7 8 (93328210768593) false).map Grid.toRows)
private def box30336_13_gram11_left : Option (Grid 12) := box30336_13_gram11_leftRows.map Grid.ofRows
private theorem box30336_13_gram11_left_eq : splitChild? row30336Orientation.signs box30336_13_gram11_run0 0 0 7 8 (93328210768593) false = box30336_13_gram11_left := by decide +kernel

private def box30336_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram11_run0 0 0 7 8 (93328210768593) true).map Grid.toRows)
private def box30336_13_gram11_right : Option (Grid 12) := box30336_13_gram11_rightRows.map Grid.ofRows
private theorem box30336_13_gram11_right_eq : splitChild? row30336Orientation.signs box30336_13_gram11_run0 0 0 7 8 (93328210768593) true = box30336_13_gram11_right := by decide +kernel

private def box30336_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram11_left.bind (run row30336Orientation.signs 4 0xa3b7ba87b38775b4))).map Grid.toRows)
private def box30336_13_gram12_run0 : Option (Grid 12) := box30336_13_gram12_run0Rows.map Grid.ofRows
private theorem box30336_13_gram12_run0_eq : (box30336_13_gram11_left.bind (run row30336Orientation.signs 4 0xa3b7ba87b38775b4)) = box30336_13_gram12_run0 := by decide +kernel

private theorem box30336_13_gram12_run : box30336_13_gram11_left.bind (run row30336Orientation.signs 4 0xa3b7ba87b38775b4) = box30336_13_gram12_run0 :=
  box30336_13_gram12_run0_eq

private def box30336_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram12_run0 0 0 4 7 (-104269197212973) false).map Grid.toRows)
private def box30336_13_gram12_left : Option (Grid 12) := box30336_13_gram12_leftRows.map Grid.ofRows
private theorem box30336_13_gram12_left_eq : splitChild? row30336Orientation.signs box30336_13_gram12_run0 0 0 4 7 (-104269197212973) false = box30336_13_gram12_left := by decide +kernel

private def box30336_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram12_run0 0 0 4 7 (-104269197212973) true).map Grid.toRows)
private def box30336_13_gram12_right : Option (Grid 12) := box30336_13_gram12_rightRows.map Grid.ofRows
private theorem box30336_13_gram12_right_eq : splitChild? row30336Orientation.signs box30336_13_gram12_run0 0 0 4 7 (-104269197212973) true = box30336_13_gram12_right := by decide +kernel

private def box30336_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram12_left.bind (run row30336Orientation.signs 32 0x763276917261725161302130321063b831b7b6a772a632a62176728575b491b471b475a4ba94b694a6946184b174817460a2603254a17691859198719571b4717251a0515021213021a8a3b781b731b7b9a7a1976487618782a632a675b471b491a471a4ba94a6946184ba74a974b1748174b4715471))).map Grid.toRows)
private def box30336_13_gram13_run0 : Option (Grid 12) := box30336_13_gram13_run0Rows.map Grid.ofRows
private theorem box30336_13_gram13_run0_eq : (box30336_13_gram12_left.bind (run row30336Orientation.signs 32 0x763276917261725161302130321063b831b7b6a772a632a62176728575b491b471b475a4ba94b694a6946184b174817460a2603254a17691859198719571b4717251a0515021213021a8a3b781b731b7b9a7a1976487618782a632a675b471b491a471a4ba94a6946184ba74a974b1748174b4715471)) = box30336_13_gram13_run0 := by decide +kernel

private def box30336_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram13_run0.bind (run row30336Orientation.signs 27 0x763276917261725161302130321063b831b7b6a772a632a62176728575b491b471b475a4ba94b694a6946184b174817460a2603254a1))).map Grid.toRows)
private def box30336_13_gram13_run32 : Option (Grid 12) := box30336_13_gram13_run32Rows.map Grid.ofRows
private theorem box30336_13_gram13_run32_eq : (box30336_13_gram13_run0.bind (run row30336Orientation.signs 27 0x763276917261725161302130321063b831b7b6a772a632a62176728575b491b471b475a4ba94b694a6946184b174817460a2603254a1)) = box30336_13_gram13_run32 := by decide +kernel

private theorem box30336_13_gram13_run : box30336_13_gram12_left.bind (run row30336Orientation.signs 59 0x763276917261725161302130321063b831b7b6a772a632a62176728575b491b471b475a4ba94b694a6946184b174817460a2603254a17691859198719571b4717251a0515021213021a8a3b781b731b7b9a7a1976487618782a632a675b471b491a471a4ba94a6946184ba74a974b1748174b4715471) = box30336_13_gram13_run32 :=
  run_from_eq row30336Orientation.signs 32 27 0x763276917261725161302130321063b831b7b6a772a632a62176728575b491b471b475a4ba94b694a6946184b174817460a2603254a17691859198719571b4717251a0515021213021a8a3b781b731b7b9a7a1976487618782a632a675b471b491a471a4ba94a6946184ba74a974b1748174b4715471 box30336_13_gram13_run0_eq (box30336_13_gram13_run32_eq)

def box30336_13_gram13 : Tree 12 := .close 59 0x763276917261725161302130321063b831b7b6a772a632a62176728575b491b471b475a4ba94b694a6946184b174817460a2603254a17691859198719571b4717251a0515021213021a8a3b781b731b7b9a7a1976487618782a632a675b471b491a471a4ba94a6946184ba74a974b1748174b4715471
private theorem box30336_13_gram13_checked : box30336_13_gram13.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box30336_13_gram13_run (by decide +kernel)

private def box30336_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram12_right.bind (run row30336Orientation.signs 9 0xba74b174b47181b782a691a471a4a694a974))).map Grid.toRows)
private def box30336_13_gram14_run0 : Option (Grid 12) := box30336_13_gram14_run0Rows.map Grid.ofRows
private theorem box30336_13_gram14_run0_eq : (box30336_13_gram12_right.bind (run row30336Orientation.signs 9 0xba74b174b47181b782a691a471a4a694a974)) = box30336_13_gram14_run0 := by decide +kernel

private theorem box30336_13_gram14_run : box30336_13_gram12_right.bind (run row30336Orientation.signs 9 0xba74b174b47181b782a691a471a4a694a974) = box30336_13_gram14_run0 :=
  box30336_13_gram14_run0_eq

private def box30336_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram14_run0 0 0 7 8 (82387224324215) false).map Grid.toRows)
private def box30336_13_gram14_left : Option (Grid 12) := box30336_13_gram14_leftRows.map Grid.ofRows
private theorem box30336_13_gram14_left_eq : splitChild? row30336Orientation.signs box30336_13_gram14_run0 0 0 7 8 (82387224324215) false = box30336_13_gram14_left := by decide +kernel

private def box30336_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram14_run0 0 0 7 8 (82387224324215) true).map Grid.toRows)
private def box30336_13_gram14_right : Option (Grid 12) := box30336_13_gram14_rightRows.map Grid.ofRows
private theorem box30336_13_gram14_right_eq : splitChild? row30336Orientation.signs box30336_13_gram14_run0 0 0 7 8 (82387224324215) true = box30336_13_gram14_right := by decide +kernel

private def box30336_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram14_left.bind (run row30336Orientation.signs 29 0x321021b932a831b7b28782969286b1a571b482a39271b25172512130321072a832a821a8a3b731b7b9a7ba8782a675b4a8949874817498715471))).map Grid.toRows)
private def box30336_13_gram15_run0 : Option (Grid 12) := box30336_13_gram15_run0Rows.map Grid.ofRows
private theorem box30336_13_gram15_run0_eq : (box30336_13_gram14_left.bind (run row30336Orientation.signs 29 0x321021b932a831b7b28782969286b1a571b482a39271b25172512130321072a832a821a8a3b731b7b9a7ba8782a675b4a8949874817498715471)) = box30336_13_gram15_run0 := by decide +kernel

private theorem box30336_13_gram15_run : box30336_13_gram14_left.bind (run row30336Orientation.signs 29 0x321021b932a831b7b28782969286b1a571b482a39271b25172512130321072a832a821a8a3b731b7b9a7ba8782a675b4a8949874817498715471) = box30336_13_gram15_run0 :=
  box30336_13_gram15_run0_eq

def box30336_13_gram15 : Tree 12 := .close 29 0x321021b932a831b7b28782969286b1a571b482a39271b25172512130321072a832a821a8a3b731b7b9a7ba8782a675b4a8949874817498715471
private theorem box30336_13_gram15_checked : box30336_13_gram15.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box30336_13_gram15_run (by decide +kernel)

private def box30336_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram14_right.bind (run row30336Orientation.signs 32 0x21a5a174a2632130321063b8a3b731b7b6a732a62176b1a571b4ba7472637691b471321063b831b7b6a72176b1a5a6946184b691769172a8a3b7b9a7ba876487b387618761848174))).map Grid.toRows)
private def box30336_13_gram16_run0 : Option (Grid 12) := box30336_13_gram16_run0Rows.map Grid.ofRows
private theorem box30336_13_gram16_run0_eq : (box30336_13_gram14_right.bind (run row30336Orientation.signs 32 0x21a5a174a2632130321063b8a3b731b7b6a732a62176b1a571b4ba7472637691b471321063b831b7b6a72176b1a5a6946184b691769172a8a3b7b9a7ba876487b387618761848174)) = box30336_13_gram16_run0 := by decide +kernel

private def box30336_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram16_run0.bind (run row30336Orientation.signs 4 0x21a5a174a2632130))).map Grid.toRows)
private def box30336_13_gram16_run32 : Option (Grid 12) := box30336_13_gram16_run32Rows.map Grid.ofRows
private theorem box30336_13_gram16_run32_eq : (box30336_13_gram16_run0.bind (run row30336Orientation.signs 4 0x21a5a174a2632130)) = box30336_13_gram16_run32 := by decide +kernel

private theorem box30336_13_gram16_run : box30336_13_gram14_right.bind (run row30336Orientation.signs 36 0x21a5a174a2632130321063b8a3b731b7b6a732a62176b1a571b4ba7472637691b471321063b831b7b6a72176b1a5a6946184b691769172a8a3b7b9a7ba876487b387618761848174) = box30336_13_gram16_run32 :=
  run_from_eq row30336Orientation.signs 32 4 0x21a5a174a2632130321063b8a3b731b7b6a732a62176b1a571b4ba7472637691b471321063b831b7b6a72176b1a5a6946184b691769172a8a3b7b9a7ba876487b387618761848174 box30336_13_gram16_run0_eq (box30336_13_gram16_run32_eq)

def box30336_13_gram16 : Tree 12 := .close 36 0x21a5a174a2632130321063b8a3b731b7b6a732a62176b1a571b4ba7472637691b471321063b831b7b6a72176b1a5a6946184b691769172a8a3b7b9a7ba876487b387618761848174
private theorem box30336_13_gram16_checked : box30336_13_gram16.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box30336_13_gram16_run (by decide +kernel)

def box30336_13_gram14 : Tree 12 := .split 9 0xba74b174b47181b782a691a471a4a694a974 7 8 (82387224324215) box30336_13_gram15 box30336_13_gram16
private theorem box30336_13_gram14_checked : box30336_13_gram14.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box30336_13_gram14_run box30336_13_gram14_left_eq box30336_13_gram14_right_eq box30336_13_gram15_checked box30336_13_gram16_checked

def box30336_13_gram12 : Tree 12 := .split 4 0xa3b7ba87b38775b4 4 7 (-104269197212973) box30336_13_gram13 box30336_13_gram14
private theorem box30336_13_gram12_checked : box30336_13_gram12.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box30336_13_gram12_run box30336_13_gram12_left_eq box30336_13_gram12_right_eq box30336_13_gram13_checked box30336_13_gram14_checked

private def box30336_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram11_right.bind (run row30336Orientation.signs 32 0x217621a57283a2632130321032a621767263321063b831b772a67286217671b4b6917691b67182a6b1a5a694618472a8a3b781b7b9a7ba87a6876487b3878174))).map Grid.toRows)
private def box30336_13_gram17_run0 : Option (Grid 12) := box30336_13_gram17_run0Rows.map Grid.ofRows
private theorem box30336_13_gram17_run0_eq : (box30336_13_gram11_right.bind (run row30336Orientation.signs 32 0x217621a57283a2632130321032a621767263321063b831b772a67286217671b4b6917691b67182a6b1a5a694618472a8a3b781b7b9a7ba87a6876487b3878174)) = box30336_13_gram17_run0 := by decide +kernel

private theorem box30336_13_gram17_run : box30336_13_gram11_right.bind (run row30336Orientation.signs 32 0x217621a57283a2632130321032a621767263321063b831b772a67286217671b4b6917691b67182a6b1a5a694618472a8a3b781b7b9a7ba87a6876487b3878174) = box30336_13_gram17_run0 :=
  box30336_13_gram17_run0_eq

def box30336_13_gram17 : Tree 12 := .close 32 0x217621a57283a2632130321032a621767263321063b831b772a67286217671b4b6917691b67182a6b1a5a694618472a8a3b781b7b9a7ba87a6876487b3878174
private theorem box30336_13_gram17_checked : box30336_13_gram17.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box30336_13_gram17_run (by decide +kernel)

def box30336_13_gram11 : Tree 12 := .split 10 0xba74a174ba94b971b471648771b491a471a4a974 7 8 (93328210768593) box30336_13_gram12 box30336_13_gram17
theorem box30336_13_gram11_checked : box30336_13_gram11.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box30336_13_gram11_run box30336_13_gram11_left_eq box30336_13_gram11_right_eq box30336_13_gram12_checked box30336_13_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
