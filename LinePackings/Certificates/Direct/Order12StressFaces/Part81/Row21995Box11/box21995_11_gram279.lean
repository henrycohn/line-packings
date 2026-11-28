module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.Bounds

/-! # Gram checks for row 21995 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_11_gram279_run : box21995_11_gram211_right.bind (run row21995Orientation.signs 0 0x0) = box21995_11_gram211_right :=
  run_from_zero row21995Orientation.signs 0 box21995_11_gram211_right

private def box21995_11_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram211_right 0 0 0 5 (186737609111148) false).map Grid.toRows)
private def box21995_11_gram279_left : Option (Grid 12) := box21995_11_gram279_leftRows.map Grid.ofRows
private theorem box21995_11_gram279_left_eq : splitChild? row21995Orientation.signs box21995_11_gram211_right 0 0 0 5 (186737609111148) false = box21995_11_gram279_left := by decide +kernel

private def box21995_11_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram211_right 0 0 0 5 (186737609111148) true).map Grid.toRows)
private def box21995_11_gram279_right : Option (Grid 12) := box21995_11_gram279_rightRows.map Grid.ofRows
private theorem box21995_11_gram279_right_eq : splitChild? row21995Orientation.signs box21995_11_gram211_right 0 0 0 5 (186737609111148) true = box21995_11_gram279_right := by decide +kernel

private def box21995_11_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram279_left.bind (run row21995Orientation.signs 10 0x7032321073858053a0b2b251b051805121505310))).map Grid.toRows)
private def box21995_11_gram280_run0 : Option (Grid 12) := box21995_11_gram280_run0Rows.map Grid.ofRows
private theorem box21995_11_gram280_run0_eq : (box21995_11_gram279_left.bind (run row21995Orientation.signs 10 0x7032321073858053a0b2b251b051805121505310)) = box21995_11_gram280_run0 := by decide +kernel

private theorem box21995_11_gram280_run : box21995_11_gram279_left.bind (run row21995Orientation.signs 10 0x7032321073858053a0b2b251b051805121505310) = box21995_11_gram280_run0 :=
  box21995_11_gram280_run0_eq

private def box21995_11_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram280_run0 0 0 1 11 (148636230956848) false).map Grid.toRows)
private def box21995_11_gram280_left : Option (Grid 12) := box21995_11_gram280_leftRows.map Grid.ofRows
private theorem box21995_11_gram280_left_eq : splitChild? row21995Orientation.signs box21995_11_gram280_run0 0 0 1 11 (148636230956848) false = box21995_11_gram280_left := by decide +kernel

private def box21995_11_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram280_run0 0 0 1 11 (148636230956848) true).map Grid.toRows)
private def box21995_11_gram280_right : Option (Grid 12) := box21995_11_gram280_rightRows.map Grid.ofRows
private theorem box21995_11_gram280_right_eq : splitChild? row21995Orientation.signs box21995_11_gram280_run0 0 0 1 11 (148636230956848) true = box21995_11_gram280_right := by decide +kernel

private def box21995_11_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram280_left.bind (run row21995Orientation.signs 23 0x60b2b69060b2b69060b2b69060b2b69060b2b253b09191b0b310a1b9b39898b1b09191b0b6908130809390b1b051))).map Grid.toRows)
private def box21995_11_gram281_run0 : Option (Grid 12) := box21995_11_gram281_run0Rows.map Grid.ofRows
private theorem box21995_11_gram281_run0_eq : (box21995_11_gram280_left.bind (run row21995Orientation.signs 23 0x60b2b69060b2b69060b2b69060b2b69060b2b253b09191b0b310a1b9b39898b1b09191b0b6908130809390b1b051)) = box21995_11_gram281_run0 := by decide +kernel

private theorem box21995_11_gram281_run : box21995_11_gram280_left.bind (run row21995Orientation.signs 23 0x60b2b69060b2b69060b2b69060b2b69060b2b253b09191b0b310a1b9b39898b1b09191b0b6908130809390b1b051) = box21995_11_gram281_run0 :=
  box21995_11_gram281_run0_eq

private def box21995_11_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram281_run0 0 0 0 5 (175995856655868) false).map Grid.toRows)
private def box21995_11_gram281_left : Option (Grid 12) := box21995_11_gram281_leftRows.map Grid.ofRows
private theorem box21995_11_gram281_left_eq : splitChild? row21995Orientation.signs box21995_11_gram281_run0 0 0 0 5 (175995856655868) false = box21995_11_gram281_left := by decide +kernel

private def box21995_11_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram281_run0 0 0 0 5 (175995856655868) true).map Grid.toRows)
private def box21995_11_gram281_right : Option (Grid 12) := box21995_11_gram281_rightRows.map Grid.ofRows
private theorem box21995_11_gram281_right_eq : splitChild? row21995Orientation.signs box21995_11_gram281_run0 0 0 0 5 (175995856655868) true = box21995_11_gram281_right := by decide +kernel

private def box21995_11_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram281_left.bind (run row21995Orientation.signs 5 0x98b18130809390b1b051))).map Grid.toRows)
private def box21995_11_gram282_run0 : Option (Grid 12) := box21995_11_gram282_run0Rows.map Grid.ofRows
private theorem box21995_11_gram282_run0_eq : (box21995_11_gram281_left.bind (run row21995Orientation.signs 5 0x98b18130809390b1b051)) = box21995_11_gram282_run0 := by decide +kernel

private theorem box21995_11_gram282_run : box21995_11_gram281_left.bind (run row21995Orientation.signs 5 0x98b18130809390b1b051) = box21995_11_gram282_run0 :=
  box21995_11_gram282_run0_eq

def box21995_11_gram282 : Tree 12 := .close 5 0x98b18130809390b1b051
private theorem box21995_11_gram282_checked : box21995_11_gram282.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram281_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram282_run (by decide +kernel)

private def box21995_11_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram281_right.bind (run row21995Orientation.signs 32 0x765465727462764275b154b142b1b7917691b2919781987192719741b4a07190b46094609740651074ba71ba97b8a0974296b7a461a4a194a1749283b762764242b176917491709140919781947182719741a6b0b4a0b690b4609460712074ba97b8a097b7a461a47194a094a164b25360b2b762764242b1769174914091978194719741a6b0b4a06190b460946074ba97b8a097b7a461a47194a094749140919781a6b0b4a0b690b460946021307120321074baa0977194a094a06460b2b7324091a6b0b690b460946074ba81b997b8b398a097a06498b3b25360b2b732a6b0b690b460a1b997b8b398a09798b3b25360b2b732a091978191b0b6902130b7207120321097b8b398738598b3b753b2537153705360b2b351b251b051b690325021505310))).map Grid.toRows)
private def box21995_11_gram283_run0 : Option (Grid 12) := box21995_11_gram283_run0Rows.map Grid.ofRows
private theorem box21995_11_gram283_run0_eq : (box21995_11_gram281_right.bind (run row21995Orientation.signs 32 0x765465727462764275b154b142b1b7917691b2919781987192719741b4a07190b46094609740651074ba71ba97b8a0974296b7a461a4a194a1749283b762764242b176917491709140919781947182719741a6b0b4a0b690b4609460712074ba97b8a097b7a461a47194a094a164b25360b2b762764242b1769174914091978194719741a6b0b4a06190b460946074ba97b8a097b7a461a47194a094749140919781a6b0b4a0b690b460946021307120321074baa0977194a094a06460b2b7324091a6b0b690b460946074ba81b997b8b398a097a06498b3b25360b2b732a6b0b690b460a1b997b8b398a09798b3b25360b2b732a091978191b0b6902130b7207120321097b8b398738598b3b753b2537153705360b2b351b251b051b690325021505310)) = box21995_11_gram283_run0 := by decide +kernel

private def box21995_11_gram283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram283_run0.bind (run row21995Orientation.signs 32 0x765465727462764275b154b142b1b7917691b2919781987192719741b4a07190b46094609740651074ba71ba97b8a0974296b7a461a4a194a1749283b762764242b176917491709140919781947182719741a6b0b4a0b690b4609460712074ba97b8a097b7a461a47194a094a164b25360b2b762764242b1769174914091978194719741a6b0b4a06190b460946074ba97b8a097b7a461a47194a094749140919781a6b0b4a0b690b460946021307120321074baa0977194a094a06460b2b7324091a6b0b690b460946074ba81b997b8b398a097a06498b3b25360b2b732a6b0b690b460))).map Grid.toRows)
private def box21995_11_gram283_run32 : Option (Grid 12) := box21995_11_gram283_run32Rows.map Grid.ofRows
private theorem box21995_11_gram283_run32_eq : (box21995_11_gram283_run0.bind (run row21995Orientation.signs 32 0x765465727462764275b154b142b1b7917691b2919781987192719741b4a07190b46094609740651074ba71ba97b8a0974296b7a461a4a194a1749283b762764242b176917491709140919781947182719741a6b0b4a0b690b4609460712074ba97b8a097b7a461a47194a094a164b25360b2b762764242b1769174914091978194719741a6b0b4a06190b460946074ba97b8a097b7a461a47194a094749140919781a6b0b4a0b690b460946021307120321074baa0977194a094a06460b2b7324091a6b0b690b460946074ba81b997b8b398a097a06498b3b25360b2b732a6b0b690b460)) = box21995_11_gram283_run32 := by decide +kernel

private def box21995_11_gram283_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram283_run32.bind (run row21995Orientation.signs 32 0x765465727462764275b154b142b1b7917691b2919781987192719741b4a07190b46094609740651074ba71ba97b8a0974296b7a461a4a194a1749283b762764242b176917491709140919781947182719741a6b0b4a0b690b4609460712074ba97b8a097b7a461a47194a094a164b25360b2b762764242b1769174914091978194719741a6b0b4a06190b460946074ba97b8a097b7a461a47194a094749140919781a6b0))).map Grid.toRows)
private def box21995_11_gram283_run64 : Option (Grid 12) := box21995_11_gram283_run64Rows.map Grid.ofRows
private theorem box21995_11_gram283_run64_eq : (box21995_11_gram283_run32.bind (run row21995Orientation.signs 32 0x765465727462764275b154b142b1b7917691b2919781987192719741b4a07190b46094609740651074ba71ba97b8a0974296b7a461a4a194a1749283b762764242b176917491709140919781947182719741a6b0b4a0b690b4609460712074ba97b8a097b7a461a47194a094a164b25360b2b762764242b1769174914091978194719741a6b0b4a06190b460946074ba97b8a097b7a461a47194a094749140919781a6b0)) = box21995_11_gram283_run64 := by decide +kernel

private def box21995_11_gram283_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram283_run64.bind (run row21995Orientation.signs 32 0x765465727462764275b154b142b1b7917691b2919781987192719741b4a07190b46094609740651074ba71ba97b8a0974296b7a461a4a194a1749283b762764242b176917491709140919781947182719741a6b0b4a0b690b4609460712074ba97b8a097))).map Grid.toRows)
private def box21995_11_gram283_run96 : Option (Grid 12) := box21995_11_gram283_run96Rows.map Grid.ofRows
private theorem box21995_11_gram283_run96_eq : (box21995_11_gram283_run64.bind (run row21995Orientation.signs 32 0x765465727462764275b154b142b1b7917691b2919781987192719741b4a07190b46094609740651074ba71ba97b8a0974296b7a461a4a194a1749283b762764242b176917491709140919781947182719741a6b0b4a0b690b4609460712074ba97b8a097)) = box21995_11_gram283_run96 := by decide +kernel

private def box21995_11_gram283_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram283_run96.bind (run row21995Orientation.signs 18 0x765465727462764275b154b142b1b7917691b2919781987192719741b4a07190b4609460))).map Grid.toRows)
private def box21995_11_gram283_run128 : Option (Grid 12) := box21995_11_gram283_run128Rows.map Grid.ofRows
private theorem box21995_11_gram283_run128_eq : (box21995_11_gram283_run96.bind (run row21995Orientation.signs 18 0x765465727462764275b154b142b1b7917691b2919781987192719741b4a07190b4609460)) = box21995_11_gram283_run128 := by decide +kernel

private theorem box21995_11_gram283_run : box21995_11_gram281_right.bind (run row21995Orientation.signs 146 0x765465727462764275b154b142b1b7917691b2919781987192719741b4a07190b46094609740651074ba71ba97b8a0974296b7a461a4a194a1749283b762764242b176917491709140919781947182719741a6b0b4a0b690b4609460712074ba97b8a097b7a461a47194a094a164b25360b2b762764242b1769174914091978194719741a6b0b4a06190b460946074ba97b8a097b7a461a47194a094749140919781a6b0b4a0b690b460946021307120321074baa0977194a094a06460b2b7324091a6b0b690b460946074ba81b997b8b398a097a06498b3b25360b2b732a6b0b690b460a1b997b8b398a09798b3b25360b2b732a091978191b0b6902130b7207120321097b8b398738598b3b753b2537153705360b2b351b251b051b690325021505310) = box21995_11_gram283_run128 :=
  run_from_eq row21995Orientation.signs 32 114 0x765465727462764275b154b142b1b7917691b2919781987192719741b4a07190b46094609740651074ba71ba97b8a0974296b7a461a4a194a1749283b762764242b176917491709140919781947182719741a6b0b4a0b690b4609460712074ba97b8a097b7a461a47194a094a164b25360b2b762764242b1769174914091978194719741a6b0b4a06190b460946074ba97b8a097b7a461a47194a094749140919781a6b0b4a0b690b460946021307120321074baa0977194a094a06460b2b7324091a6b0b690b460946074ba81b997b8b398a097a06498b3b25360b2b732a6b0b690b460a1b997b8b398a09798b3b25360b2b732a091978191b0b6902130b7207120321097b8b398738598b3b753b2537153705360b2b351b251b051b690325021505310 box21995_11_gram283_run0_eq (run_from_eq row21995Orientation.signs 32 82 0x765465727462764275b154b142b1b7917691b2919781987192719741b4a07190b46094609740651074ba71ba97b8a0974296b7a461a4a194a1749283b762764242b176917491709140919781947182719741a6b0b4a0b690b4609460712074ba97b8a097b7a461a47194a094a164b25360b2b762764242b1769174914091978194719741a6b0b4a06190b460946074ba97b8a097b7a461a47194a094749140919781a6b0b4a0b690b460946021307120321074baa0977194a094a06460b2b7324091a6b0b690b460946074ba81b997b8b398a097a06498b3b25360b2b732a6b0b690b460 box21995_11_gram283_run32_eq (run_from_eq row21995Orientation.signs 32 50 0x765465727462764275b154b142b1b7917691b2919781987192719741b4a07190b46094609740651074ba71ba97b8a0974296b7a461a4a194a1749283b762764242b176917491709140919781947182719741a6b0b4a0b690b4609460712074ba97b8a097b7a461a47194a094a164b25360b2b762764242b1769174914091978194719741a6b0b4a06190b460946074ba97b8a097b7a461a47194a094749140919781a6b0 box21995_11_gram283_run64_eq (run_from_eq row21995Orientation.signs 32 18 0x765465727462764275b154b142b1b7917691b2919781987192719741b4a07190b46094609740651074ba71ba97b8a0974296b7a461a4a194a1749283b762764242b176917491709140919781947182719741a6b0b4a0b690b4609460712074ba97b8a097 box21995_11_gram283_run96_eq (box21995_11_gram283_run128_eq))))

def box21995_11_gram283 : Tree 12 := .close 146 0x765465727462764275b154b142b1b7917691b2919781987192719741b4a07190b46094609740651074ba71ba97b8a0974296b7a461a4a194a1749283b762764242b176917491709140919781947182719741a6b0b4a0b690b4609460712074ba97b8a097b7a461a47194a094a164b25360b2b762764242b1769174914091978194719741a6b0b4a06190b460946074ba97b8a097b7a461a47194a094749140919781a6b0b4a0b690b460946021307120321074baa0977194a094a06460b2b7324091a6b0b690b460946074ba81b997b8b398a097a06498b3b25360b2b732a6b0b690b460a1b997b8b398a09798b3b25360b2b732a091978191b0b6902130b7207120321097b8b398738598b3b753b2537153705360b2b351b251b051b690325021505310
private theorem box21995_11_gram283_checked : box21995_11_gram283.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram281_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram283_run (by decide +kernel)

def box21995_11_gram281 : Tree 12 := .split 23 0x60b2b69060b2b69060b2b69060b2b69060b2b253b09191b0b310a1b9b39898b1b09191b0b6908130809390b1b051 0 5 (175995856655868) box21995_11_gram282 box21995_11_gram283
private theorem box21995_11_gram281_checked : box21995_11_gram281.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram280_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram281_run box21995_11_gram281_left_eq box21995_11_gram281_right_eq box21995_11_gram282_checked box21995_11_gram283_checked

private def box21995_11_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram280_right.bind (run row21995Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box21995_11_gram284_run0 : Option (Grid 12) := box21995_11_gram284_run0Rows.map Grid.ofRows
private theorem box21995_11_gram284_run0_eq : (box21995_11_gram280_right.bind (run row21995Orientation.signs 1 0x98b1)) = box21995_11_gram284_run0 := by decide +kernel

private theorem box21995_11_gram284_run : box21995_11_gram280_right.bind (run row21995Orientation.signs 1 0x98b1) = box21995_11_gram284_run0 :=
  box21995_11_gram284_run0_eq

def box21995_11_gram284 : Tree 12 := .close 1 0x98b1
private theorem box21995_11_gram284_checked : box21995_11_gram284.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram280_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram284_run (by decide +kernel)

def box21995_11_gram280 : Tree 12 := .split 10 0x7032321073858053a0b2b251b051805121505310 1 11 (148636230956848) box21995_11_gram281 box21995_11_gram284
private theorem box21995_11_gram280_checked : box21995_11_gram280.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram279_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram280_run box21995_11_gram280_left_eq box21995_11_gram280_right_eq box21995_11_gram281_checked box21995_11_gram284_checked

private theorem box21995_11_gram285_run : box21995_11_gram279_right.bind (run row21995Orientation.signs 0 0x0) = box21995_11_gram279_right :=
  run_from_zero row21995Orientation.signs 0 box21995_11_gram279_right

private def box21995_11_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram279_right 0 0 1 11 (148636230956848) false).map Grid.toRows)
private def box21995_11_gram285_left : Option (Grid 12) := box21995_11_gram285_leftRows.map Grid.ofRows
private theorem box21995_11_gram285_left_eq : splitChild? row21995Orientation.signs box21995_11_gram279_right 0 0 1 11 (148636230956848) false = box21995_11_gram285_left := by decide +kernel

private def box21995_11_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram279_right 0 0 1 11 (148636230956848) true).map Grid.toRows)
private def box21995_11_gram285_right : Option (Grid 12) := box21995_11_gram285_rightRows.map Grid.ofRows
private theorem box21995_11_gram285_right_eq : splitChild? row21995Orientation.signs box21995_11_gram279_right 0 0 1 11 (148636230956848) true = box21995_11_gram285_right := by decide +kernel

private theorem box21995_11_gram286_run : box21995_11_gram285_left.bind (run row21995Orientation.signs 0 0x0) = box21995_11_gram285_left :=
  run_from_zero row21995Orientation.signs 0 box21995_11_gram285_left

private def box21995_11_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram285_left 0 0 0 5 (197479361566427) false).map Grid.toRows)
private def box21995_11_gram286_left : Option (Grid 12) := box21995_11_gram286_leftRows.map Grid.ofRows
private theorem box21995_11_gram286_left_eq : splitChild? row21995Orientation.signs box21995_11_gram285_left 0 0 0 5 (197479361566427) false = box21995_11_gram286_left := by decide +kernel

private def box21995_11_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram285_left 0 0 0 5 (197479361566427) true).map Grid.toRows)
private def box21995_11_gram286_right : Option (Grid 12) := box21995_11_gram286_rightRows.map Grid.ofRows
private theorem box21995_11_gram286_right_eq : splitChild? row21995Orientation.signs box21995_11_gram285_left 0 0 0 5 (197479361566427) true = box21995_11_gram286_right := by decide +kernel

private def box21995_11_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram286_left.bind (run row21995Orientation.signs 20 0xa097a1b997b8b732703291b0b7203210b398738598b39083b253805390b1b351b051325021505310))).map Grid.toRows)
private def box21995_11_gram287_run0 : Option (Grid 12) := box21995_11_gram287_run0Rows.map Grid.ofRows
private theorem box21995_11_gram287_run0_eq : (box21995_11_gram286_left.bind (run row21995Orientation.signs 20 0xa097a1b997b8b732703291b0b7203210b398738598b39083b253805390b1b351b051325021505310)) = box21995_11_gram287_run0 := by decide +kernel

private theorem box21995_11_gram287_run : box21995_11_gram286_left.bind (run row21995Orientation.signs 20 0xa097a1b997b8b732703291b0b7203210b398738598b39083b253805390b1b351b051325021505310) = box21995_11_gram287_run0 :=
  box21995_11_gram287_run0_eq

private def box21995_11_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram287_run0 0 0 1 11 (143038946386314) false).map Grid.toRows)
private def box21995_11_gram287_left : Option (Grid 12) := box21995_11_gram287_leftRows.map Grid.ofRows
private theorem box21995_11_gram287_left_eq : splitChild? row21995Orientation.signs box21995_11_gram287_run0 0 0 1 11 (143038946386314) false = box21995_11_gram287_left := by decide +kernel

private def box21995_11_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram287_run0 0 0 1 11 (143038946386314) true).map Grid.toRows)
private def box21995_11_gram287_right : Option (Grid 12) := box21995_11_gram287_rightRows.map Grid.ofRows
private theorem box21995_11_gram287_right_eq : splitChild? row21995Orientation.signs box21995_11_gram287_run0 0 0 1 11 (143038946386314) true = box21995_11_gram287_right := by decide +kernel

private def box21995_11_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram287_left.bind (run row21995Orientation.signs 14 0xb69060b2b253a09191b0b690b720b310b39898b360b290b1b051b690))).map Grid.toRows)
private def box21995_11_gram288_run0 : Option (Grid 12) := box21995_11_gram288_run0Rows.map Grid.ofRows
private theorem box21995_11_gram288_run0_eq : (box21995_11_gram287_left.bind (run row21995Orientation.signs 14 0xb69060b2b253a09191b0b690b720b310b39898b360b290b1b051b690)) = box21995_11_gram288_run0 := by decide +kernel

private theorem box21995_11_gram288_run : box21995_11_gram287_left.bind (run row21995Orientation.signs 14 0xb69060b2b253a09191b0b690b720b310b39898b360b290b1b051b690) = box21995_11_gram288_run0 :=
  box21995_11_gram288_run0_eq

private def box21995_11_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram288_run0 0 0 0 5 (192108485338787) false).map Grid.toRows)
private def box21995_11_gram288_left : Option (Grid 12) := box21995_11_gram288_leftRows.map Grid.ofRows
private theorem box21995_11_gram288_left_eq : splitChild? row21995Orientation.signs box21995_11_gram288_run0 0 0 0 5 (192108485338787) false = box21995_11_gram288_left := by decide +kernel

private def box21995_11_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram288_run0 0 0 0 5 (192108485338787) true).map Grid.toRows)
private def box21995_11_gram288_right : Option (Grid 12) := box21995_11_gram288_rightRows.map Grid.ofRows
private theorem box21995_11_gram288_right_eq : splitChild? row21995Orientation.signs box21995_11_gram288_run0 0 0 0 5 (192108485338787) true = box21995_11_gram288_right := by decide +kernel

private def box21995_11_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram288_left.bind (run row21995Orientation.signs 32 0xa764764242b1769174919781a6b0b4a0b6906190b460946074ba81b9a0977194a094a06498b3b25360b2b7324091a6b091b0b690b49094607120321074ba97b8b398a097738598b39083b253805360b2b732753290b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_11_gram289_run0 : Option (Grid 12) := box21995_11_gram289_run0Rows.map Grid.ofRows
private theorem box21995_11_gram289_run0_eq : (box21995_11_gram288_left.bind (run row21995Orientation.signs 32 0xa764764242b1769174919781a6b0b4a0b6906190b460946074ba81b9a0977194a094a06498b3b25360b2b7324091a6b091b0b690b49094607120321074ba97b8b398a097738598b39083b253805360b2b732753290b1b351b251b051b460325021505310)) = box21995_11_gram289_run0 := by decide +kernel

private def box21995_11_gram289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram289_run0.bind (run row21995Orientation.signs 18 0xa764764242b1769174919781a6b0b4a0b6906190b460946074ba81b9a0977194a094a064))).map Grid.toRows)
private def box21995_11_gram289_run32 : Option (Grid 12) := box21995_11_gram289_run32Rows.map Grid.ofRows
private theorem box21995_11_gram289_run32_eq : (box21995_11_gram289_run0.bind (run row21995Orientation.signs 18 0xa764764242b1769174919781a6b0b4a0b6906190b460946074ba81b9a0977194a094a064)) = box21995_11_gram289_run32 := by decide +kernel

private theorem box21995_11_gram289_run : box21995_11_gram288_left.bind (run row21995Orientation.signs 50 0xa764764242b1769174919781a6b0b4a0b6906190b460946074ba81b9a0977194a094a06498b3b25360b2b7324091a6b091b0b690b49094607120321074ba97b8b398a097738598b39083b253805360b2b732753290b1b351b251b051b460325021505310) = box21995_11_gram289_run32 :=
  run_from_eq row21995Orientation.signs 32 18 0xa764764242b1769174919781a6b0b4a0b6906190b460946074ba81b9a0977194a094a06498b3b25360b2b7324091a6b091b0b690b49094607120321074ba97b8b398a097738598b39083b253805360b2b732753290b1b351b251b051b460325021505310 box21995_11_gram289_run0_eq (box21995_11_gram289_run32_eq)

def box21995_11_gram289 : Tree 12 := .close 50 0xa764764242b1769174919781a6b0b4a0b6906190b460946074ba81b9a0977194a094a06498b3b25360b2b7324091a6b091b0b690b49094607120321074ba97b8b398a097738598b39083b253805360b2b732753290b1b351b251b051b460325021505310
private theorem box21995_11_gram289_checked : box21995_11_gram289.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram288_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram289_run (by decide +kernel)

private def box21995_11_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram288_right.bind (run row21995Orientation.signs 32 0xa9719741946074ba71a997b8a194a16460b2b732409191b0b690a690b4906190946071203210b398738598b39083b253805360b2a0b1b351b251b05121505310))).map Grid.toRows)
private def box21995_11_gram290_run0 : Option (Grid 12) := box21995_11_gram290_run0Rows.map Grid.ofRows
private theorem box21995_11_gram290_run0_eq : (box21995_11_gram288_right.bind (run row21995Orientation.signs 32 0xa9719741946074ba71a997b8a194a16460b2b732409191b0b690a690b4906190946071203210b398738598b39083b253805360b2a0b1b351b251b05121505310)) = box21995_11_gram290_run0 := by decide +kernel

private theorem box21995_11_gram290_run : box21995_11_gram288_right.bind (run row21995Orientation.signs 32 0xa9719741946074ba71a997b8a194a16460b2b732409191b0b690a690b4906190946071203210b398738598b39083b253805360b2a0b1b351b251b05121505310) = box21995_11_gram290_run0 :=
  box21995_11_gram290_run0_eq

def box21995_11_gram290 : Tree 12 := .close 32 0xa9719741946074ba71a997b8a194a16460b2b732409191b0b690a690b4906190946071203210b398738598b39083b253805360b2a0b1b351b251b05121505310
private theorem box21995_11_gram290_checked : box21995_11_gram290.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram288_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram290_run (by decide +kernel)

def box21995_11_gram288 : Tree 12 := .split 14 0xb69060b2b253a09191b0b690b720b310b39898b360b290b1b051b690 0 5 (192108485338787) box21995_11_gram289 box21995_11_gram290
private theorem box21995_11_gram288_checked : box21995_11_gram288.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram287_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram288_run box21995_11_gram288_left_eq box21995_11_gram288_right_eq box21995_11_gram289_checked box21995_11_gram290_checked

private def box21995_11_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram287_right.bind (run row21995Orientation.signs 6 0xb031b39898b3b39898b3b351))).map Grid.toRows)
private def box21995_11_gram291_run0 : Option (Grid 12) := box21995_11_gram291_run0Rows.map Grid.ofRows
private theorem box21995_11_gram291_run0_eq : (box21995_11_gram287_right.bind (run row21995Orientation.signs 6 0xb031b39898b3b39898b3b351)) = box21995_11_gram291_run0 := by decide +kernel

private theorem box21995_11_gram291_run : box21995_11_gram287_right.bind (run row21995Orientation.signs 6 0xb031b39898b3b39898b3b351) = box21995_11_gram291_run0 :=
  box21995_11_gram291_run0_eq

def box21995_11_gram291 : Tree 12 := .close 6 0xb031b39898b3b39898b3b351
private theorem box21995_11_gram291_checked : box21995_11_gram291.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram287_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram291_run (by decide +kernel)

def box21995_11_gram287 : Tree 12 := .split 20 0xa097a1b997b8b732703291b0b7203210b398738598b39083b253805390b1b351b051325021505310 1 11 (143038946386314) box21995_11_gram288 box21995_11_gram291
private theorem box21995_11_gram287_checked : box21995_11_gram287.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram286_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram287_run box21995_11_gram287_left_eq box21995_11_gram287_right_eq box21995_11_gram288_checked box21995_11_gram291_checked

private def box21995_11_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram286_right.bind (run row21995Orientation.signs 32 0xb7a1b7919781b75171baa1b9b7a491a4a19474919781b4a094a0a190b4609460b72074a970a9a0977194a094a06460b240919781b6909460a6407120a097719498b3b253215360b240919781a6b074bab398a0977194b4609460321074ba98b3b753b253215360b24091b690a690b4609460321097b8b398a09798b3215360b2a0914091b6909460b753b253a0b260b24091b6909460b72071203210b39898b3b253215360b270324091b69094603210a1b997b8b39898b3b753b253215360b291b0b6903210b398738598b39083b25321538053b351b051325021505310))).map Grid.toRows)
private def box21995_11_gram292_run0 : Option (Grid 12) := box21995_11_gram292_run0Rows.map Grid.ofRows
private theorem box21995_11_gram292_run0_eq : (box21995_11_gram286_right.bind (run row21995Orientation.signs 32 0xb7a1b7919781b75171baa1b9b7a491a4a19474919781b4a094a0a190b4609460b72074a970a9a0977194a094a06460b240919781b6909460a6407120a097719498b3b253215360b240919781a6b074bab398a0977194b4609460321074ba98b3b753b253215360b24091b690a690b4609460321097b8b398a09798b3215360b2a0914091b6909460b753b253a0b260b24091b6909460b72071203210b39898b3b253215360b270324091b69094603210a1b997b8b39898b3b753b253215360b291b0b6903210b398738598b39083b25321538053b351b051325021505310)) = box21995_11_gram292_run0 := by decide +kernel

private def box21995_11_gram292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram292_run0.bind (run row21995Orientation.signs 32 0xb7a1b7919781b75171baa1b9b7a491a4a19474919781b4a094a0a190b4609460b72074a970a9a0977194a094a06460b240919781b6909460a6407120a097719498b3b253215360b240919781a6b074bab398a0977194b4609460321074ba98b3b753b253215360b24091b690a690b4609460321097b8b398a09798b3215360b2a0914091b6909460b753b253a0b260b24091b6909460b72071203210b398))).map Grid.toRows)
private def box21995_11_gram292_run32 : Option (Grid 12) := box21995_11_gram292_run32Rows.map Grid.ofRows
private theorem box21995_11_gram292_run32_eq : (box21995_11_gram292_run0.bind (run row21995Orientation.signs 32 0xb7a1b7919781b75171baa1b9b7a491a4a19474919781b4a094a0a190b4609460b72074a970a9a0977194a094a06460b240919781b6909460a6407120a097719498b3b253215360b240919781a6b074bab398a0977194b4609460321074ba98b3b753b253215360b24091b690a690b4609460321097b8b398a09798b3215360b2a0914091b6909460b753b253a0b260b24091b6909460b72071203210b398)) = box21995_11_gram292_run32 := by decide +kernel

private def box21995_11_gram292_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram292_run32.bind (run row21995Orientation.signs 32 0xb7a1b7919781b75171baa1b9b7a491a4a19474919781b4a094a0a190b4609460b72074a970a9a0977194a094a06460b240919781b6909460a6407120a097719498b3b253215360b240919781a6b074bab398a0977194b4609460321074ba))).map Grid.toRows)
private def box21995_11_gram292_run64 : Option (Grid 12) := box21995_11_gram292_run64Rows.map Grid.ofRows
private theorem box21995_11_gram292_run64_eq : (box21995_11_gram292_run32.bind (run row21995Orientation.signs 32 0xb7a1b7919781b75171baa1b9b7a491a4a19474919781b4a094a0a190b4609460b72074a970a9a0977194a094a06460b240919781b6909460a6407120a097719498b3b253215360b240919781a6b074bab398a0977194b4609460321074ba)) = box21995_11_gram292_run64 := by decide +kernel

private def box21995_11_gram292_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram292_run64.bind (run row21995Orientation.signs 15 0xb7a1b7919781b75171baa1b9b7a491a4a19474919781b4a094a0a190b460))).map Grid.toRows)
private def box21995_11_gram292_run96 : Option (Grid 12) := box21995_11_gram292_run96Rows.map Grid.ofRows
private theorem box21995_11_gram292_run96_eq : (box21995_11_gram292_run64.bind (run row21995Orientation.signs 15 0xb7a1b7919781b75171baa1b9b7a491a4a19474919781b4a094a0a190b460)) = box21995_11_gram292_run96 := by decide +kernel

private theorem box21995_11_gram292_run : box21995_11_gram286_right.bind (run row21995Orientation.signs 111 0xb7a1b7919781b75171baa1b9b7a491a4a19474919781b4a094a0a190b4609460b72074a970a9a0977194a094a06460b240919781b6909460a6407120a097719498b3b253215360b240919781a6b074bab398a0977194b4609460321074ba98b3b753b253215360b24091b690a690b4609460321097b8b398a09798b3215360b2a0914091b6909460b753b253a0b260b24091b6909460b72071203210b39898b3b253215360b270324091b69094603210a1b997b8b39898b3b753b253215360b291b0b6903210b398738598b39083b25321538053b351b051325021505310) = box21995_11_gram292_run96 :=
  run_from_eq row21995Orientation.signs 32 79 0xb7a1b7919781b75171baa1b9b7a491a4a19474919781b4a094a0a190b4609460b72074a970a9a0977194a094a06460b240919781b6909460a6407120a097719498b3b253215360b240919781a6b074bab398a0977194b4609460321074ba98b3b753b253215360b24091b690a690b4609460321097b8b398a09798b3215360b2a0914091b6909460b753b253a0b260b24091b6909460b72071203210b39898b3b253215360b270324091b69094603210a1b997b8b39898b3b753b253215360b291b0b6903210b398738598b39083b25321538053b351b051325021505310 box21995_11_gram292_run0_eq (run_from_eq row21995Orientation.signs 32 47 0xb7a1b7919781b75171baa1b9b7a491a4a19474919781b4a094a0a190b4609460b72074a970a9a0977194a094a06460b240919781b6909460a6407120a097719498b3b253215360b240919781a6b074bab398a0977194b4609460321074ba98b3b753b253215360b24091b690a690b4609460321097b8b398a09798b3215360b2a0914091b6909460b753b253a0b260b24091b6909460b72071203210b398 box21995_11_gram292_run32_eq (run_from_eq row21995Orientation.signs 32 15 0xb7a1b7919781b75171baa1b9b7a491a4a19474919781b4a094a0a190b4609460b72074a970a9a0977194a094a06460b240919781b6909460a6407120a097719498b3b253215360b240919781a6b074bab398a0977194b4609460321074ba box21995_11_gram292_run64_eq (box21995_11_gram292_run96_eq)))

def box21995_11_gram292 : Tree 12 := .close 111 0xb7a1b7919781b75171baa1b9b7a491a4a19474919781b4a094a0a190b4609460b72074a970a9a0977194a094a06460b240919781b6909460a6407120a097719498b3b253215360b240919781a6b074bab398a0977194b4609460321074ba98b3b753b253215360b24091b690a690b4609460321097b8b398a09798b3215360b2a0914091b6909460b753b253a0b260b24091b6909460b72071203210b39898b3b253215360b270324091b69094603210a1b997b8b39898b3b753b253215360b291b0b6903210b398738598b39083b25321538053b351b051325021505310
private theorem box21995_11_gram292_checked : box21995_11_gram292.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram286_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram292_run (by decide +kernel)

def box21995_11_gram286 : Tree 12 := .split 0 0x0 0 5 (197479361566427) box21995_11_gram287 box21995_11_gram292
private theorem box21995_11_gram286_checked : box21995_11_gram286.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram285_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram286_run box21995_11_gram286_left_eq box21995_11_gram286_right_eq box21995_11_gram287_checked box21995_11_gram292_checked

private def box21995_11_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram285_right.bind (run row21995Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box21995_11_gram293_run0 : Option (Grid 12) := box21995_11_gram293_run0Rows.map Grid.ofRows
private theorem box21995_11_gram293_run0_eq : (box21995_11_gram285_right.bind (run row21995Orientation.signs 1 0x98b1)) = box21995_11_gram293_run0 := by decide +kernel

private theorem box21995_11_gram293_run : box21995_11_gram285_right.bind (run row21995Orientation.signs 1 0x98b1) = box21995_11_gram293_run0 :=
  box21995_11_gram293_run0_eq

def box21995_11_gram293 : Tree 12 := .close 1 0x98b1
private theorem box21995_11_gram293_checked : box21995_11_gram293.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram285_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram293_run (by decide +kernel)

def box21995_11_gram285 : Tree 12 := .split 0 0x0 1 11 (148636230956848) box21995_11_gram286 box21995_11_gram293
private theorem box21995_11_gram285_checked : box21995_11_gram285.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram279_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram285_run box21995_11_gram285_left_eq box21995_11_gram285_right_eq box21995_11_gram286_checked box21995_11_gram293_checked

def box21995_11_gram279 : Tree 12 := .split 0 0x0 0 5 (186737609111148) box21995_11_gram280 box21995_11_gram285
theorem box21995_11_gram279_checked : box21995_11_gram279.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram211_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram279_run box21995_11_gram279_left_eq box21995_11_gram279_right_eq box21995_11_gram280_checked box21995_11_gram285_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
