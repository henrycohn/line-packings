module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box11.Bounds

/-! # Gram checks for row 27823 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27823_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram0_left.bind (run row27823Orientation.signs 1 0xb253))).map Grid.toRows)
private def box27823_11_gram1_run0 : Option (Grid 12) := box27823_11_gram1_run0Rows.map Grid.ofRows
private theorem box27823_11_gram1_run0_eq : (box27823_11_gram0_left.bind (run row27823Orientation.signs 1 0xb253)) = box27823_11_gram1_run0 := by decide +kernel

private theorem box27823_11_gram1_run : box27823_11_gram0_left.bind (run row27823Orientation.signs 1 0xb253) = box27823_11_gram1_run0 :=
  box27823_11_gram1_run0_eq

private def box27823_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram1_run0 0 0 1 11 (102232002536535) false).map Grid.toRows)
private def box27823_11_gram1_left : Option (Grid 12) := box27823_11_gram1_leftRows.map Grid.ofRows
private theorem box27823_11_gram1_left_eq : splitChild? row27823Orientation.signs box27823_11_gram1_run0 0 0 1 11 (102232002536535) false = box27823_11_gram1_left := by decide +kernel

private def box27823_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram1_run0 0 0 1 11 (102232002536535) true).map Grid.toRows)
private def box27823_11_gram1_right : Option (Grid 12) := box27823_11_gram1_rightRows.map Grid.ofRows
private theorem box27823_11_gram1_right_eq : splitChild? row27823Orientation.signs box27823_11_gram1_run0 0 0 1 11 (102232002536535) true = box27823_11_gram1_right := by decide +kernel

private def box27823_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram1_left.bind (run row27823Orientation.signs 3 0x4210321021b5))).map Grid.toRows)
private def box27823_11_gram2_run0 : Option (Grid 12) := box27823_11_gram2_run0Rows.map Grid.ofRows
private theorem box27823_11_gram2_run0_eq : (box27823_11_gram1_left.bind (run row27823Orientation.signs 3 0x4210321021b5)) = box27823_11_gram2_run0 := by decide +kernel

private theorem box27823_11_gram2_run : box27823_11_gram1_left.bind (run row27823Orientation.signs 3 0x4210321021b5) = box27823_11_gram2_run0 :=
  box27823_11_gram2_run0_eq

private def box27823_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram2_run0 0 0 3 11 (-133678086045055) false).map Grid.toRows)
private def box27823_11_gram2_left : Option (Grid 12) := box27823_11_gram2_leftRows.map Grid.ofRows
private theorem box27823_11_gram2_left_eq : splitChild? row27823Orientation.signs box27823_11_gram2_run0 0 0 3 11 (-133678086045055) false = box27823_11_gram2_left := by decide +kernel

private def box27823_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram2_run0 0 0 3 11 (-133678086045055) true).map Grid.toRows)
private def box27823_11_gram2_right : Option (Grid 12) := box27823_11_gram2_rightRows.map Grid.ofRows
private theorem box27823_11_gram2_right_eq : splitChild? row27823Orientation.signs box27823_11_gram2_run0 0 0 3 11 (-133678086045055) true = box27823_11_gram2_right := by decide +kernel

private def box27823_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram2_left.bind (run row27823Orientation.signs 29 0xb0a7ba4242314321213032b942a792b692b3b49374939753b253925353b2423143b932b997b873b8a2b792b632b598b3b753b253925353b243b1))).map Grid.toRows)
private def box27823_11_gram3_run0 : Option (Grid 12) := box27823_11_gram3_run0Rows.map Grid.ofRows
private theorem box27823_11_gram3_run0_eq : (box27823_11_gram2_left.bind (run row27823Orientation.signs 29 0xb0a7ba4242314321213032b942a792b692b3b49374939753b253925353b2423143b932b997b873b8a2b792b632b598b3b753b253925353b243b1)) = box27823_11_gram3_run0 := by decide +kernel

private theorem box27823_11_gram3_run : box27823_11_gram2_left.bind (run row27823Orientation.signs 29 0xb0a7ba4242314321213032b942a792b692b3b49374939753b253925353b2423143b932b997b873b8a2b792b632b598b3b753b253925353b243b1) = box27823_11_gram3_run0 :=
  box27823_11_gram3_run0_eq

def box27823_11_gram3 : Tree 12 := .close 29 0xb0a7ba4242314321213032b942a792b692b3b49374939753b253925353b2423143b932b997b873b8a2b792b632b598b3b753b253925353b243b1
private theorem box27823_11_gram3_checked : box27823_11_gram3.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box27823_11_gram3_run (by decide +kernel)

private theorem box27823_11_gram4_run : box27823_11_gram2_right.bind (run row27823Orientation.signs 0 0x0) = box27823_11_gram2_right :=
  run_from_zero row27823Orientation.signs 0 box27823_11_gram2_right

private def box27823_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram2_right 0 0 1 11 (70901178868052) false).map Grid.toRows)
private def box27823_11_gram4_left : Option (Grid 12) := box27823_11_gram4_leftRows.map Grid.ofRows
private theorem box27823_11_gram4_left_eq : splitChild? row27823Orientation.signs box27823_11_gram2_right 0 0 1 11 (70901178868052) false = box27823_11_gram4_left := by decide +kernel

private def box27823_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram2_right 0 0 1 11 (70901178868052) true).map Grid.toRows)
private def box27823_11_gram4_right : Option (Grid 12) := box27823_11_gram4_rightRows.map Grid.ofRows
private theorem box27823_11_gram4_right_eq : splitChild? row27823Orientation.signs box27823_11_gram2_right 0 0 1 11 (70901178868052) true = box27823_11_gram4_right := by decide +kernel

private def box27823_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram4_left.bind (run row27823Orientation.signs 2 0x502121b5))).map Grid.toRows)
private def box27823_11_gram5_run0 : Option (Grid 12) := box27823_11_gram5_run0Rows.map Grid.ofRows
private theorem box27823_11_gram5_run0_eq : (box27823_11_gram4_left.bind (run row27823Orientation.signs 2 0x502121b5)) = box27823_11_gram5_run0 := by decide +kernel

private theorem box27823_11_gram5_run : box27823_11_gram4_left.bind (run row27823Orientation.signs 2 0x502121b5) = box27823_11_gram5_run0 :=
  box27823_11_gram5_run0_eq

private def box27823_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram5_run0 0 0 3 11 (-115647733438396) false).map Grid.toRows)
private def box27823_11_gram5_left : Option (Grid 12) := box27823_11_gram5_leftRows.map Grid.ofRows
private theorem box27823_11_gram5_left_eq : splitChild? row27823Orientation.signs box27823_11_gram5_run0 0 0 3 11 (-115647733438396) false = box27823_11_gram5_left := by decide +kernel

private def box27823_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram5_run0 0 0 3 11 (-115647733438396) true).map Grid.toRows)
private def box27823_11_gram5_right : Option (Grid 12) := box27823_11_gram5_rightRows.map Grid.ofRows
private theorem box27823_11_gram5_right_eq : splitChild? row27823Orientation.signs box27823_11_gram5_run0 0 0 3 11 (-115647733438396) true = box27823_11_gram5_right := by decide +kernel

private def box27823_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram5_left.bind (run row27823Orientation.signs 6 0x63b943b973b898b3b753b253))).map Grid.toRows)
private def box27823_11_gram6_run0 : Option (Grid 12) := box27823_11_gram6_run0Rows.map Grid.ofRows
private theorem box27823_11_gram6_run0_eq : (box27823_11_gram5_left.bind (run row27823Orientation.signs 6 0x63b943b973b898b3b753b253)) = box27823_11_gram6_run0 := by decide +kernel

private theorem box27823_11_gram6_run : box27823_11_gram5_left.bind (run row27823Orientation.signs 6 0x63b943b973b898b3b753b253) = box27823_11_gram6_run0 :=
  box27823_11_gram6_run0_eq

private def box27823_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram6_run0 0 0 1 11 (55235767033811) false).map Grid.toRows)
private def box27823_11_gram6_left : Option (Grid 12) := box27823_11_gram6_leftRows.map Grid.ofRows
private theorem box27823_11_gram6_left_eq : splitChild? row27823Orientation.signs box27823_11_gram6_run0 0 0 1 11 (55235767033811) false = box27823_11_gram6_left := by decide +kernel

private def box27823_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram6_run0 0 0 1 11 (55235767033811) true).map Grid.toRows)
private def box27823_11_gram6_right : Option (Grid 12) := box27823_11_gram6_rightRows.map Grid.ofRows
private theorem box27823_11_gram6_right_eq : splitChild? row27823Orientation.signs box27823_11_gram6_run0 0 0 1 11 (55235767033811) true = box27823_11_gram6_right := by decide +kernel

private def box27823_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram6_left.bind (run row27823Orientation.signs 32 0xa386a27665b3a5736053a1b2a3727632ba8163b9a1b2ba819681a27661b3a1b27632ba81321063b9a27663b5a1b27632ba819681532121b0321063b932b992b6a27661b561b365b2a1b2763252b1ba819681b251b051502121b0321063b9a27661b565b260b2763252b19681b251b051502121b0321032b992b661b592b361b3b251b051502121b0321063b965b252b19681b25161b5819391b361b39253403121b0321091b881b376b265b243b152b150b1b251b031))).map Grid.toRows)
private def box27823_11_gram7_run0 : Option (Grid 12) := box27823_11_gram7_run0Rows.map Grid.ofRows
private theorem box27823_11_gram7_run0_eq : (box27823_11_gram6_left.bind (run row27823Orientation.signs 32 0xa386a27665b3a5736053a1b2a3727632ba8163b9a1b2ba819681a27661b3a1b27632ba81321063b9a27663b5a1b27632ba819681532121b0321063b932b992b6a27661b561b365b2a1b2763252b1ba819681b251b051502121b0321063b9a27661b565b260b2763252b19681b251b051502121b0321032b992b661b592b361b3b251b051502121b0321063b965b252b19681b25161b5819391b361b39253403121b0321091b881b376b265b243b152b150b1b251b031)) = box27823_11_gram7_run0 := by decide +kernel

private def box27823_11_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram7_run0.bind (run row27823Orientation.signs 32 0xa386a27665b3a5736053a1b2a3727632ba8163b9a1b2ba819681a27661b3a1b27632ba81321063b9a27663b5a1b27632ba819681532121b0321063b932b992b6a27661b561b365b2a1b2763252b1ba819681b251b051502121b0321063b9a27661b565b260b2763252b19681b251b051502121b03210))).map Grid.toRows)
private def box27823_11_gram7_run32 : Option (Grid 12) := box27823_11_gram7_run32Rows.map Grid.ofRows
private theorem box27823_11_gram7_run32_eq : (box27823_11_gram7_run0.bind (run row27823Orientation.signs 32 0xa386a27665b3a5736053a1b2a3727632ba8163b9a1b2ba819681a27661b3a1b27632ba81321063b9a27663b5a1b27632ba819681532121b0321063b932b992b6a27661b561b365b2a1b2763252b1ba819681b251b051502121b0321063b9a27661b565b260b2763252b19681b251b051502121b03210)) = box27823_11_gram7_run32 := by decide +kernel

private def box27823_11_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram7_run32.bind (run row27823Orientation.signs 27 0xa386a27665b3a5736053a1b2a3727632ba8163b9a1b2ba819681a27661b3a1b27632ba81321063b9a27663b5a1b27632ba8196815321))).map Grid.toRows)
private def box27823_11_gram7_run64 : Option (Grid 12) := box27823_11_gram7_run64Rows.map Grid.ofRows
private theorem box27823_11_gram7_run64_eq : (box27823_11_gram7_run32.bind (run row27823Orientation.signs 27 0xa386a27665b3a5736053a1b2a3727632ba8163b9a1b2ba819681a27661b3a1b27632ba81321063b9a27663b5a1b27632ba8196815321)) = box27823_11_gram7_run64 := by decide +kernel

private theorem box27823_11_gram7_run : box27823_11_gram6_left.bind (run row27823Orientation.signs 91 0xa386a27665b3a5736053a1b2a3727632ba8163b9a1b2ba819681a27661b3a1b27632ba81321063b9a27663b5a1b27632ba819681532121b0321063b932b992b6a27661b561b365b2a1b2763252b1ba819681b251b051502121b0321063b9a27661b565b260b2763252b19681b251b051502121b0321032b992b661b592b361b3b251b051502121b0321063b965b252b19681b25161b5819391b361b39253403121b0321091b881b376b265b243b152b150b1b251b031) = box27823_11_gram7_run64 :=
  run_from_eq row27823Orientation.signs 32 59 0xa386a27665b3a5736053a1b2a3727632ba8163b9a1b2ba819681a27661b3a1b27632ba81321063b9a27663b5a1b27632ba819681532121b0321063b932b992b6a27661b561b365b2a1b2763252b1ba819681b251b051502121b0321063b9a27661b565b260b2763252b19681b251b051502121b0321032b992b661b592b361b3b251b051502121b0321063b965b252b19681b25161b5819391b361b39253403121b0321091b881b376b265b243b152b150b1b251b031 box27823_11_gram7_run0_eq (run_from_eq row27823Orientation.signs 32 27 0xa386a27665b3a5736053a1b2a3727632ba8163b9a1b2ba819681a27661b3a1b27632ba81321063b9a27663b5a1b27632ba819681532121b0321063b932b992b6a27661b561b365b2a1b2763252b1ba819681b251b051502121b0321063b9a27661b565b260b2763252b19681b251b051502121b03210 box27823_11_gram7_run32_eq (box27823_11_gram7_run64_eq))

private def box27823_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram7_run64 0 0 3 11 (-124662909741726) false).map Grid.toRows)
private def box27823_11_gram7_left : Option (Grid 12) := box27823_11_gram7_leftRows.map Grid.ofRows
private theorem box27823_11_gram7_left_eq : splitChild? row27823Orientation.signs box27823_11_gram7_run64 0 0 3 11 (-124662909741726) false = box27823_11_gram7_left := by decide +kernel

private def box27823_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram7_run64 0 0 3 11 (-124662909741726) true).map Grid.toRows)
private def box27823_11_gram7_right : Option (Grid 12) := box27823_11_gram7_rightRows.map Grid.ofRows
private theorem box27823_11_gram7_right_eq : splitChild? row27823Orientation.signs box27823_11_gram7_run64 0 0 3 11 (-124662909741726) true = box27823_11_gram7_right := by decide +kernel

private def box27823_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram7_left.bind (run row27823Orientation.signs 29 0xa310a3b9a9b6a1b6a094a18484938193a062a981968190314031ba4043b9a19498b391b361b3b493a953a053605353b260b2a562a06243b1b031))).map Grid.toRows)
private def box27823_11_gram8_run0 : Option (Grid 12) := box27823_11_gram8_run0Rows.map Grid.ofRows
private theorem box27823_11_gram8_run0_eq : (box27823_11_gram7_left.bind (run row27823Orientation.signs 29 0xa310a3b9a9b6a1b6a094a18484938193a062a981968190314031ba4043b9a19498b391b361b3b493a953a053605353b260b2a562a06243b1b031)) = box27823_11_gram8_run0 := by decide +kernel

private theorem box27823_11_gram8_run : box27823_11_gram7_left.bind (run row27823Orientation.signs 29 0xa310a3b9a9b6a1b6a094a18484938193a062a981968190314031ba4043b9a19498b391b361b3b493a953a053605353b260b2a562a06243b1b031) = box27823_11_gram8_run0 :=
  box27823_11_gram8_run0_eq

def box27823_11_gram8 : Tree 12 := .close 29 0xa310a3b9a9b6a1b6a094a18484938193a062a981968190314031ba4043b9a19498b391b361b3b493a953a053605353b260b2a562a06243b1b031
private theorem box27823_11_gram8_checked : box27823_11_gram8.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box27823_11_gram8_run (by decide +kernel)

private def box27823_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram7_right.bind (run row27823Orientation.signs 32 0x321032a721a661b5a394a194a9b3ba4365b2a372613252b132b14391ba81a981b25121b0b49063b9a276a19498b391b381b3b493a953a1b2a372a562763232b1ba81b031))).map Grid.toRows)
private def box27823_11_gram9_run0 : Option (Grid 12) := box27823_11_gram9_run0Rows.map Grid.ofRows
private theorem box27823_11_gram9_run0_eq : (box27823_11_gram7_right.bind (run row27823Orientation.signs 32 0x321032a721a661b5a394a194a9b3ba4365b2a372613252b132b14391ba81a981b25121b0b49063b9a276a19498b391b381b3b493a953a1b2a372a562763232b1ba81b031)) = box27823_11_gram9_run0 := by decide +kernel

private def box27823_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram9_run0.bind (run row27823Orientation.signs 2 0x321032a7))).map Grid.toRows)
private def box27823_11_gram9_run32 : Option (Grid 12) := box27823_11_gram9_run32Rows.map Grid.ofRows
private theorem box27823_11_gram9_run32_eq : (box27823_11_gram9_run0.bind (run row27823Orientation.signs 2 0x321032a7)) = box27823_11_gram9_run32 := by decide +kernel

private theorem box27823_11_gram9_run : box27823_11_gram7_right.bind (run row27823Orientation.signs 34 0x321032a721a661b5a394a194a9b3ba4365b2a372613252b132b14391ba81a981b25121b0b49063b9a276a19498b391b381b3b493a953a1b2a372a562763232b1ba81b031) = box27823_11_gram9_run32 :=
  run_from_eq row27823Orientation.signs 32 2 0x321032a721a661b5a394a194a9b3ba4365b2a372613252b132b14391ba81a981b25121b0b49063b9a276a19498b391b381b3b493a953a1b2a372a562763232b1ba81b031 box27823_11_gram9_run0_eq (box27823_11_gram9_run32_eq)

def box27823_11_gram9 : Tree 12 := .close 34 0x321032a721a661b5a394a194a9b3ba4365b2a372613252b132b14391ba81a981b25121b0b49063b9a276a19498b391b381b3b493a953a1b2a372a562763232b1ba81b031
private theorem box27823_11_gram9_checked : box27823_11_gram9.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box27823_11_gram9_run (by decide +kernel)

def box27823_11_gram7 : Tree 12 := .split 91 0xa386a27665b3a5736053a1b2a3727632ba8163b9a1b2ba819681a27661b3a1b27632ba81321063b9a27663b5a1b27632ba819681532121b0321063b932b992b6a27661b561b365b2a1b2763252b1ba819681b251b051502121b0321063b9a27661b565b260b2763252b19681b251b051502121b0321032b992b661b592b361b3b251b051502121b0321063b965b252b19681b25161b5819391b361b39253403121b0321091b881b376b265b243b152b150b1b251b031 3 11 (-124662909741726) box27823_11_gram8 box27823_11_gram9
private theorem box27823_11_gram7_checked : box27823_11_gram7.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box27823_11_gram7_run box27823_11_gram7_left_eq box27823_11_gram7_right_eq box27823_11_gram8_checked box27823_11_gram9_checked

private def box27823_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram6_right.bind (run row27823Orientation.signs 26 0x30b9b0a490a4a094a062a2b1b2a1a981a281ba21a184a18660b46184b041403164a891b361b3b493849360b284b143b1ba81b031))).map Grid.toRows)
private def box27823_11_gram10_run0 : Option (Grid 12) := box27823_11_gram10_run0Rows.map Grid.ofRows
private theorem box27823_11_gram10_run0_eq : (box27823_11_gram6_right.bind (run row27823Orientation.signs 26 0x30b9b0a490a4a094a062a2b1b2a1a981a281ba21a184a18660b46184b041403164a891b361b3b493849360b284b143b1ba81b031)) = box27823_11_gram10_run0 := by decide +kernel

private theorem box27823_11_gram10_run : box27823_11_gram6_right.bind (run row27823Orientation.signs 26 0x30b9b0a490a4a094a062a2b1b2a1a981a281ba21a184a18660b46184b041403164a891b361b3b493849360b284b143b1ba81b031) = box27823_11_gram10_run0 :=
  box27823_11_gram10_run0_eq

def box27823_11_gram10 : Tree 12 := .close 26 0x30b9b0a490a4a094a062a2b1b2a1a981a281ba21a184a18660b46184b041403164a891b361b3b493849360b284b143b1ba81b031
private theorem box27823_11_gram10_checked : box27823_11_gram10.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box27823_11_gram10_run (by decide +kernel)

def box27823_11_gram6 : Tree 12 := .split 6 0x63b943b973b898b3b753b253 1 11 (55235767033811) box27823_11_gram7 box27823_11_gram10
private theorem box27823_11_gram6_checked : box27823_11_gram6.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box27823_11_gram6_run box27823_11_gram6_left_eq box27823_11_gram6_right_eq box27823_11_gram7_checked box27823_11_gram10_checked

private def box27823_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram5_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_11_gram11_run0 : Option (Grid 12) := box27823_11_gram11_run0Rows.map Grid.ofRows
private theorem box27823_11_gram11_run0_eq : (box27823_11_gram5_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_11_gram11_run0 := by decide +kernel

private theorem box27823_11_gram11_run : box27823_11_gram5_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_11_gram11_run0 :=
  box27823_11_gram11_run0_eq

private def box27823_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram11_run0 0 0 1 11 (55235767033811) false).map Grid.toRows)
private def box27823_11_gram11_left : Option (Grid 12) := box27823_11_gram11_leftRows.map Grid.ofRows
private theorem box27823_11_gram11_left_eq : splitChild? row27823Orientation.signs box27823_11_gram11_run0 0 0 1 11 (55235767033811) false = box27823_11_gram11_left := by decide +kernel

private def box27823_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram11_run0 0 0 1 11 (55235767033811) true).map Grid.toRows)
private def box27823_11_gram11_right : Option (Grid 12) := box27823_11_gram11_rightRows.map Grid.ofRows
private theorem box27823_11_gram11_right_eq : splitChild? row27823Orientation.signs box27823_11_gram11_run0 0 0 1 11 (55235767033811) true = box27823_11_gram11_right := by decide +kernel

private def box27823_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram11_left.bind (run row27823Orientation.signs 26 0xa821a1848193a18284b182b121b0b490a286a19491b384939053b051502121305310321091b881b3b49343b132b150b1b251b031))).map Grid.toRows)
private def box27823_11_gram12_run0 : Option (Grid 12) := box27823_11_gram12_run0Rows.map Grid.ofRows
private theorem box27823_11_gram12_run0_eq : (box27823_11_gram11_left.bind (run row27823Orientation.signs 26 0xa821a1848193a18284b182b121b0b490a286a19491b384939053b051502121305310321091b881b3b49343b132b150b1b251b031)) = box27823_11_gram12_run0 := by decide +kernel

private theorem box27823_11_gram12_run : box27823_11_gram11_left.bind (run row27823Orientation.signs 26 0xa821a1848193a18284b182b121b0b490a286a19491b384939053b051502121305310321091b881b3b49343b132b150b1b251b031) = box27823_11_gram12_run0 :=
  box27823_11_gram12_run0_eq

def box27823_11_gram12 : Tree 12 := .close 26 0xa821a1848193a18284b182b121b0b490a286a19491b384939053b051502121305310321091b881b3b49343b132b150b1b251b031
private theorem box27823_11_gram12_checked : box27823_11_gram12.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box27823_11_gram12_run (by decide +kernel)

private def box27823_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram11_right.bind (run row27823Orientation.signs 7 0xb25182b121b091b881b384b1b031))).map Grid.toRows)
private def box27823_11_gram13_run0 : Option (Grid 12) := box27823_11_gram13_run0Rows.map Grid.ofRows
private theorem box27823_11_gram13_run0_eq : (box27823_11_gram11_right.bind (run row27823Orientation.signs 7 0xb25182b121b091b881b384b1b031)) = box27823_11_gram13_run0 := by decide +kernel

private theorem box27823_11_gram13_run : box27823_11_gram11_right.bind (run row27823Orientation.signs 7 0xb25182b121b091b881b384b1b031) = box27823_11_gram13_run0 :=
  box27823_11_gram13_run0_eq

private def box27823_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram13_run0 0 0 3 11 (-106632557135066) false).map Grid.toRows)
private def box27823_11_gram13_left : Option (Grid 12) := box27823_11_gram13_leftRows.map Grid.ofRows
private theorem box27823_11_gram13_left_eq : splitChild? row27823Orientation.signs box27823_11_gram13_run0 0 0 3 11 (-106632557135066) false = box27823_11_gram13_left := by decide +kernel

private def box27823_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram13_run0 0 0 3 11 (-106632557135066) true).map Grid.toRows)
private def box27823_11_gram13_right : Option (Grid 12) := box27823_11_gram13_rightRows.map Grid.ofRows
private theorem box27823_11_gram13_right_eq : splitChild? row27823Orientation.signs box27823_11_gram13_run0 0 0 3 11 (-106632557135066) true = box27823_11_gram13_right := by decide +kernel

private def box27823_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram13_left.bind (run row27823Orientation.signs 21 0xa062a2b1a0b160b1b2a1ba81a02121b061a861b5a184849381934391a281b25121b098b391b343b1b031))).map Grid.toRows)
private def box27823_11_gram14_run0 : Option (Grid 12) := box27823_11_gram14_run0Rows.map Grid.ofRows
private theorem box27823_11_gram14_run0_eq : (box27823_11_gram13_left.bind (run row27823Orientation.signs 21 0xa062a2b1a0b160b1b2a1ba81a02121b061a861b5a184849381934391a281b25121b098b391b343b1b031)) = box27823_11_gram14_run0 := by decide +kernel

private theorem box27823_11_gram14_run : box27823_11_gram13_left.bind (run row27823Orientation.signs 21 0xa062a2b1a0b160b1b2a1ba81a02121b061a861b5a184849381934391a281b25121b098b391b343b1b031) = box27823_11_gram14_run0 :=
  box27823_11_gram14_run0_eq

def box27823_11_gram14 : Tree 12 := .close 21 0xa062a2b1a0b160b1b2a1ba81a02121b061a861b5a184849381934391a281b25121b098b391b343b1b031
private theorem box27823_11_gram14_checked : box27823_11_gram14.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box27823_11_gram14_run (by decide +kernel)

private def box27823_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram13_right.bind (run row27823Orientation.signs 23 0xa062a2b160b1b2a1ba81a081a821a02121b061a8a1848493819382b180b14391b25121b061b898b391b380b3b031))).map Grid.toRows)
private def box27823_11_gram15_run0 : Option (Grid 12) := box27823_11_gram15_run0Rows.map Grid.ofRows
private theorem box27823_11_gram15_run0_eq : (box27823_11_gram13_right.bind (run row27823Orientation.signs 23 0xa062a2b160b1b2a1ba81a081a821a02121b061a8a1848493819382b180b14391b25121b061b898b391b380b3b031)) = box27823_11_gram15_run0 := by decide +kernel

private theorem box27823_11_gram15_run : box27823_11_gram13_right.bind (run row27823Orientation.signs 23 0xa062a2b160b1b2a1ba81a081a821a02121b061a8a1848493819382b180b14391b25121b061b898b391b380b3b031) = box27823_11_gram15_run0 :=
  box27823_11_gram15_run0_eq

def box27823_11_gram15 : Tree 12 := .close 23 0xa062a2b160b1b2a1ba81a081a821a02121b061a8a1848493819382b180b14391b25121b061b898b391b380b3b031
private theorem box27823_11_gram15_checked : box27823_11_gram15.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box27823_11_gram15_run (by decide +kernel)

def box27823_11_gram13 : Tree 12 := .split 7 0xb25182b121b091b881b384b1b031 3 11 (-106632557135066) box27823_11_gram14 box27823_11_gram15
private theorem box27823_11_gram13_checked : box27823_11_gram13.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram11_right = true :=
  Tree.checkToFrom_split_eq box27823_11_gram13_run box27823_11_gram13_left_eq box27823_11_gram13_right_eq box27823_11_gram14_checked box27823_11_gram15_checked

def box27823_11_gram11 : Tree 12 := .split 1 0x98b3 1 11 (55235767033811) box27823_11_gram12 box27823_11_gram13
private theorem box27823_11_gram11_checked : box27823_11_gram11.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box27823_11_gram11_run box27823_11_gram11_left_eq box27823_11_gram11_right_eq box27823_11_gram12_checked box27823_11_gram13_checked

def box27823_11_gram5 : Tree 12 := .split 2 0x502121b5 3 11 (-115647733438396) box27823_11_gram6 box27823_11_gram11
private theorem box27823_11_gram5_checked : box27823_11_gram5.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box27823_11_gram5_run box27823_11_gram5_left_eq box27823_11_gram5_right_eq box27823_11_gram6_checked box27823_11_gram11_checked

private def box27823_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram4_right.bind (run row27823Orientation.signs 4 0x61b884b1ba81b041))).map Grid.toRows)
private def box27823_11_gram16_run0 : Option (Grid 12) := box27823_11_gram16_run0Rows.map Grid.ofRows
private theorem box27823_11_gram16_run0_eq : (box27823_11_gram4_right.bind (run row27823Orientation.signs 4 0x61b884b1ba81b041)) = box27823_11_gram16_run0 := by decide +kernel

private theorem box27823_11_gram16_run : box27823_11_gram4_right.bind (run row27823Orientation.signs 4 0x61b884b1ba81b041) = box27823_11_gram16_run0 :=
  box27823_11_gram16_run0_eq

private def box27823_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram16_run0 0 0 3 11 (-115647733438396) false).map Grid.toRows)
private def box27823_11_gram16_left : Option (Grid 12) := box27823_11_gram16_leftRows.map Grid.ofRows
private theorem box27823_11_gram16_left_eq : splitChild? row27823Orientation.signs box27823_11_gram16_run0 0 0 3 11 (-115647733438396) false = box27823_11_gram16_left := by decide +kernel

private def box27823_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram16_run0 0 0 3 11 (-115647733438396) true).map Grid.toRows)
private def box27823_11_gram16_right : Option (Grid 12) := box27823_11_gram16_rightRows.map Grid.ofRows
private theorem box27823_11_gram16_right_eq : splitChild? row27823Orientation.signs box27823_11_gram16_run0 0 0 3 11 (-115647733438396) true = box27823_11_gram16_right := by decide +kernel

private def box27823_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram16_left.bind (run row27823Orientation.signs 20 0x321032a721a7a394a2b1a98121b0a1848493b041403143b973b871b598b391b3b753b25343b1b031))).map Grid.toRows)
private def box27823_11_gram17_run0 : Option (Grid 12) := box27823_11_gram17_run0Rows.map Grid.ofRows
private theorem box27823_11_gram17_run0_eq : (box27823_11_gram16_left.bind (run row27823Orientation.signs 20 0x321032a721a7a394a2b1a98121b0a1848493b041403143b973b871b598b391b3b753b25343b1b031)) = box27823_11_gram17_run0 := by decide +kernel

private theorem box27823_11_gram17_run : box27823_11_gram16_left.bind (run row27823Orientation.signs 20 0x321032a721a7a394a2b1a98121b0a1848493b041403143b973b871b598b391b3b753b25343b1b031) = box27823_11_gram17_run0 :=
  box27823_11_gram17_run0_eq

def box27823_11_gram17 : Tree 12 := .close 20 0x321032a721a7a394a2b1a98121b0a1848493b041403143b973b871b598b391b3b753b25343b1b031
private theorem box27823_11_gram17_checked : box27823_11_gram17.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box27823_11_gram17_run (by decide +kernel)

private def box27823_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram16_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_11_gram18_run0 : Option (Grid 12) := box27823_11_gram18_run0Rows.map Grid.ofRows
private theorem box27823_11_gram18_run0_eq : (box27823_11_gram16_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_11_gram18_run0 := by decide +kernel

private theorem box27823_11_gram18_run : box27823_11_gram16_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_11_gram18_run0 :=
  box27823_11_gram18_run0_eq

private def box27823_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram18_run0 0 0 1 11 (86566590702293) false).map Grid.toRows)
private def box27823_11_gram18_left : Option (Grid 12) := box27823_11_gram18_leftRows.map Grid.ofRows
private theorem box27823_11_gram18_left_eq : splitChild? row27823Orientation.signs box27823_11_gram18_run0 0 0 1 11 (86566590702293) false = box27823_11_gram18_left := by decide +kernel

private def box27823_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram18_run0 0 0 1 11 (86566590702293) true).map Grid.toRows)
private def box27823_11_gram18_right : Option (Grid 12) := box27823_11_gram18_rightRows.map Grid.ofRows
private theorem box27823_11_gram18_right_eq : splitChild? row27823Orientation.signs box27823_11_gram18_run0 0 0 1 11 (86566590702293) true = box27823_11_gram18_right := by decide +kernel

private def box27823_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram18_left.bind (run row27823Orientation.signs 6 0xa186618464a8849384b143b1))).map Grid.toRows)
private def box27823_11_gram19_run0 : Option (Grid 12) := box27823_11_gram19_run0Rows.map Grid.ofRows
private theorem box27823_11_gram19_run0_eq : (box27823_11_gram18_left.bind (run row27823Orientation.signs 6 0xa186618464a8849384b143b1)) = box27823_11_gram19_run0 := by decide +kernel

private theorem box27823_11_gram19_run : box27823_11_gram18_left.bind (run row27823Orientation.signs 6 0xa186618464a8849384b143b1) = box27823_11_gram19_run0 :=
  box27823_11_gram19_run0_eq

private def box27823_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram19_run0 0 0 3 11 (-106632557135066) false).map Grid.toRows)
private def box27823_11_gram19_left : Option (Grid 12) := box27823_11_gram19_leftRows.map Grid.ofRows
private theorem box27823_11_gram19_left_eq : splitChild? row27823Orientation.signs box27823_11_gram19_run0 0 0 3 11 (-106632557135066) false = box27823_11_gram19_left := by decide +kernel

private def box27823_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram19_run0 0 0 3 11 (-106632557135066) true).map Grid.toRows)
private def box27823_11_gram19_right : Option (Grid 12) := box27823_11_gram19_rightRows.map Grid.ofRows
private theorem box27823_11_gram19_right_eq : splitChild? row27823Orientation.signs box27823_11_gram19_run0 0 0 3 11 (-106632557135066) true = box27823_11_gram19_right := by decide +kernel

private def box27823_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram19_left.bind (run row27823Orientation.signs 28 0xa062a2b1b2a1ba21213032a760b4a394a0949083b253a062a2b18091a98164a8a184b4938493b041403143b973b898b391b3b75343b1b031))).map Grid.toRows)
private def box27823_11_gram20_run0 : Option (Grid 12) := box27823_11_gram20_run0Rows.map Grid.ofRows
private theorem box27823_11_gram20_run0_eq : (box27823_11_gram19_left.bind (run row27823Orientation.signs 28 0xa062a2b1b2a1ba21213032a760b4a394a0949083b253a062a2b18091a98164a8a184b4938493b041403143b973b898b391b3b75343b1b031)) = box27823_11_gram20_run0 := by decide +kernel

private theorem box27823_11_gram20_run : box27823_11_gram19_left.bind (run row27823Orientation.signs 28 0xa062a2b1b2a1ba21213032a760b4a394a0949083b253a062a2b18091a98164a8a184b4938493b041403143b973b898b391b3b75343b1b031) = box27823_11_gram20_run0 :=
  box27823_11_gram20_run0_eq

def box27823_11_gram20 : Tree 12 := .close 28 0xa062a2b1b2a1ba21213032a760b4a394a0949083b253a062a2b18091a98164a8a184b4938493b041403143b973b898b391b3b75343b1b031
private theorem box27823_11_gram20_checked : box27823_11_gram20.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box27823_11_gram20_run (by decide +kernel)

private def box27823_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram19_right.bind (run row27823Orientation.signs 26 0xa0949083a062a2b180a121b0b2a0ba20b2a6a094a1848493a062a2b1ba81a981ba2121b060b4a18498b391b381b380b3b493b031))).map Grid.toRows)
private def box27823_11_gram21_run0 : Option (Grid 12) := box27823_11_gram21_run0Rows.map Grid.ofRows
private theorem box27823_11_gram21_run0_eq : (box27823_11_gram19_right.bind (run row27823Orientation.signs 26 0xa0949083a062a2b180a121b0b2a0ba20b2a6a094a1848493a062a2b1ba81a981ba2121b060b4a18498b391b381b380b3b493b031)) = box27823_11_gram21_run0 := by decide +kernel

private theorem box27823_11_gram21_run : box27823_11_gram19_right.bind (run row27823Orientation.signs 26 0xa0949083a062a2b180a121b0b2a0ba20b2a6a094a1848493a062a2b1ba81a981ba2121b060b4a18498b391b381b380b3b493b031) = box27823_11_gram21_run0 :=
  box27823_11_gram21_run0_eq

def box27823_11_gram21 : Tree 12 := .close 26 0xa0949083a062a2b180a121b0b2a0ba20b2a6a094a1848493a062a2b1ba81a981ba2121b060b4a18498b391b381b380b3b493b031
private theorem box27823_11_gram21_checked : box27823_11_gram21.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box27823_11_gram21_run (by decide +kernel)

def box27823_11_gram19 : Tree 12 := .split 6 0xa186618464a8849384b143b1 3 11 (-106632557135066) box27823_11_gram20 box27823_11_gram21
private theorem box27823_11_gram19_checked : box27823_11_gram19.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box27823_11_gram19_run box27823_11_gram19_left_eq box27823_11_gram19_right_eq box27823_11_gram20_checked box27823_11_gram21_checked

private def box27823_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram18_right.bind (run row27823Orientation.signs 29 0x913090a4a9b3a062a2b0a31060b2a062a2b09140a394a0949083a062a2b18091a98160b4a1844031a1b864a891b3b493849343b1ba81b041b031))).map Grid.toRows)
private def box27823_11_gram22_run0 : Option (Grid 12) := box27823_11_gram22_run0Rows.map Grid.ofRows
private theorem box27823_11_gram22_run0_eq : (box27823_11_gram18_right.bind (run row27823Orientation.signs 29 0x913090a4a9b3a062a2b0a31060b2a062a2b09140a394a0949083a062a2b18091a98160b4a1844031a1b864a891b3b493849343b1ba81b041b031)) = box27823_11_gram22_run0 := by decide +kernel

private theorem box27823_11_gram22_run : box27823_11_gram18_right.bind (run row27823Orientation.signs 29 0x913090a4a9b3a062a2b0a31060b2a062a2b09140a394a0949083a062a2b18091a98160b4a1844031a1b864a891b3b493849343b1ba81b041b031) = box27823_11_gram22_run0 :=
  box27823_11_gram22_run0_eq

def box27823_11_gram22 : Tree 12 := .close 29 0x913090a4a9b3a062a2b0a31060b2a062a2b09140a394a0949083a062a2b18091a98160b4a1844031a1b864a891b3b493849343b1ba81b041b031
private theorem box27823_11_gram22_checked : box27823_11_gram22.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box27823_11_gram22_run (by decide +kernel)

def box27823_11_gram18 : Tree 12 := .split 1 0x98b3 1 11 (86566590702293) box27823_11_gram19 box27823_11_gram22
private theorem box27823_11_gram18_checked : box27823_11_gram18.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box27823_11_gram18_run box27823_11_gram18_left_eq box27823_11_gram18_right_eq box27823_11_gram19_checked box27823_11_gram22_checked

def box27823_11_gram16 : Tree 12 := .split 4 0x61b884b1ba81b041 3 11 (-115647733438396) box27823_11_gram17 box27823_11_gram18
private theorem box27823_11_gram16_checked : box27823_11_gram16.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box27823_11_gram16_run box27823_11_gram16_left_eq box27823_11_gram16_right_eq box27823_11_gram17_checked box27823_11_gram18_checked

def box27823_11_gram4 : Tree 12 := .split 0 0x0 1 11 (70901178868052) box27823_11_gram5 box27823_11_gram16
private theorem box27823_11_gram4_checked : box27823_11_gram4.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box27823_11_gram4_run box27823_11_gram4_left_eq box27823_11_gram4_right_eq box27823_11_gram5_checked box27823_11_gram16_checked

def box27823_11_gram2 : Tree 12 := .split 3 0x4210321021b5 3 11 (-133678086045055) box27823_11_gram3 box27823_11_gram4
private theorem box27823_11_gram2_checked : box27823_11_gram2.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box27823_11_gram2_run box27823_11_gram2_left_eq box27823_11_gram2_right_eq box27823_11_gram3_checked box27823_11_gram4_checked

private def box27823_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram1_right.bind (run row27823Orientation.signs 23 0xa062a2b060b9a26596b4a0b4a094b493b03190314031b310a08680b4b4938493b193914398b143b1ba81b041b031))).map Grid.toRows)
private def box27823_11_gram23_run0 : Option (Grid 12) := box27823_11_gram23_run0Rows.map Grid.ofRows
private theorem box27823_11_gram23_run0_eq : (box27823_11_gram1_right.bind (run row27823Orientation.signs 23 0xa062a2b060b9a26596b4a0b4a094b493b03190314031b310a08680b4b4938493b193914398b143b1ba81b041b031)) = box27823_11_gram23_run0 := by decide +kernel

private theorem box27823_11_gram23_run : box27823_11_gram1_right.bind (run row27823Orientation.signs 23 0xa062a2b060b9a26596b4a0b4a094b493b03190314031b310a08680b4b4938493b193914398b143b1ba81b041b031) = box27823_11_gram23_run0 :=
  box27823_11_gram23_run0_eq

def box27823_11_gram23 : Tree 12 := .close 23 0xa062a2b060b9a26596b4a0b4a094b493b03190314031b310a08680b4b4938493b193914398b143b1ba81b041b031
private theorem box27823_11_gram23_checked : box27823_11_gram23.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box27823_11_gram23_run (by decide +kernel)

def box27823_11_gram1 : Tree 12 := .split 1 0xb253 1 11 (102232002536535) box27823_11_gram2 box27823_11_gram23
theorem box27823_11_gram1_checked : box27823_11_gram1.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27823_11_gram1_run box27823_11_gram1_left_eq box27823_11_gram1_right_eq box27823_11_gram2_checked box27823_11_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
