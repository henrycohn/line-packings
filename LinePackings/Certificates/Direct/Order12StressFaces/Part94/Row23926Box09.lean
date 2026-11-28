module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23926 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23926_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23926Pattern row23926Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box23926_9_start : Option (Grid 12) := box23926_9_startRows.map Grid.ofRows
private theorem box23926_9_start_eq : (some (angleStart row23926Pattern row23926Cuts (207851678114774, 208221114021707))) = box23926_9_start := by decide +kernel

private def box23926_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_9_start.bind (run row23926Orientation.signs 9 0x502121303210b1522130321042b621602130))).map Grid.toRows)
private def box23926_9_gram0_run0 : Option (Grid 12) := box23926_9_gram0_run0Rows.map Grid.ofRows
private theorem box23926_9_gram0_run0_eq : (box23926_9_start.bind (run row23926Orientation.signs 9 0x502121303210b1522130321042b621602130)) = box23926_9_gram0_run0 := by decide +kernel

private theorem box23926_9_gram0_run : box23926_9_start.bind (run row23926Orientation.signs 9 0x502121303210b1522130321042b621602130) = box23926_9_gram0_run0 :=
  box23926_9_gram0_run0_eq

private def box23926_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_9_gram0_run0 0 0 0 5 (168878730010306) false).map Grid.toRows)
private def box23926_9_gram0_left : Option (Grid 12) := box23926_9_gram0_leftRows.map Grid.ofRows
private theorem box23926_9_gram0_left_eq : splitChild? row23926Orientation.signs box23926_9_gram0_run0 0 0 0 5 (168878730010306) false = box23926_9_gram0_left := by decide +kernel

private def box23926_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_9_gram0_run0 0 0 0 5 (168878730010306) true).map Grid.toRows)
private def box23926_9_gram0_right : Option (Grid 12) := box23926_9_gram0_rightRows.map Grid.ofRows
private theorem box23926_9_gram0_right_eq : splitChild? row23926Orientation.signs box23926_9_gram0_run0 0 0 0 5 (168878730010306) true = box23926_9_gram0_right := by decide +kernel

private def box23926_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_9_gram0_left.bind (run row23926Orientation.signs 32 0x987597a485b39863956397538653b35263527532743286b14361426132515321432194b064b042b0b960216021305320b1206310321073b873859053b352b1526152b0526052b7324061b32173215321b0215021216021305320712032107053b1526152b0526052502121602130531032107385605270325021215021303210))).map Grid.toRows)
private def box23926_9_gram1_run0 : Option (Grid 12) := box23926_9_gram1_run0Rows.map Grid.ofRows
private theorem box23926_9_gram1_run0_eq : (box23926_9_gram0_left.bind (run row23926Orientation.signs 32 0x987597a485b39863956397538653b35263527532743286b14361426132515321432194b064b042b0b960216021305320b1206310321073b873859053b352b1526152b0526052b7324061b32173215321b0215021216021305320712032107053b1526152b0526052502121602130531032107385605270325021215021303210)) = box23926_9_gram1_run0 := by decide +kernel

private def box23926_9_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_9_gram1_run0.bind (run row23926Orientation.signs 32 0x987597a485b39863956397538653b35263527532743286b14361426132515321432194b064b042b0b960216021305320b1206310321073b873859053b352b152))).map Grid.toRows)
private def box23926_9_gram1_run32 : Option (Grid 12) := box23926_9_gram1_run32Rows.map Grid.ofRows
private theorem box23926_9_gram1_run32_eq : (box23926_9_gram1_run0.bind (run row23926Orientation.signs 32 0x987597a485b39863956397538653b35263527532743286b14361426132515321432194b064b042b0b960216021305320b1206310321073b873859053b352b152)) = box23926_9_gram1_run32 := by decide +kernel

private theorem box23926_9_gram1_run : box23926_9_gram0_left.bind (run row23926Orientation.signs 64 0x987597a485b39863956397538653b35263527532743286b14361426132515321432194b064b042b0b960216021305320b1206310321073b873859053b352b1526152b0526052b7324061b32173215321b0215021216021305320712032107053b1526152b0526052502121602130531032107385605270325021215021303210) = box23926_9_gram1_run32 :=
  run_from_eq row23926Orientation.signs 32 32 0x987597a485b39863956397538653b35263527532743286b14361426132515321432194b064b042b0b960216021305320b1206310321073b873859053b352b1526152b0526052b7324061b32173215321b0215021216021305320712032107053b1526152b0526052502121602130531032107385605270325021215021303210 box23926_9_gram1_run0_eq (box23926_9_gram1_run32_eq)

def box23926_9_gram1 : Tree 12 := .close 64 0x987597a485b39863956397538653b35263527532743286b14361426132515321432194b064b042b0b960216021305320b1206310321073b873859053b352b1526152b0526052b7324061b32173215321b0215021216021305320712032107053b1526152b0526052502121602130531032107385605270325021215021303210
private theorem box23926_9_gram1_checked : box23926_9_gram1.checkToFrom row23926Orientation.signs (fun _ => false) box23926_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box23926_9_gram1_run (by decide +kernel)

private def box23926_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_9_gram0_right.bind (run row23926Orientation.signs 1 0xb051))).map Grid.toRows)
private def box23926_9_gram2_run0 : Option (Grid 12) := box23926_9_gram2_run0Rows.map Grid.ofRows
private theorem box23926_9_gram2_run0_eq : (box23926_9_gram0_right.bind (run row23926Orientation.signs 1 0xb051)) = box23926_9_gram2_run0 := by decide +kernel

private theorem box23926_9_gram2_run : box23926_9_gram0_right.bind (run row23926Orientation.signs 1 0xb051) = box23926_9_gram2_run0 :=
  box23926_9_gram2_run0_eq

private def box23926_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_9_gram2_run0 0 0 0 5 (188549922016006) false).map Grid.toRows)
private def box23926_9_gram2_left : Option (Grid 12) := box23926_9_gram2_leftRows.map Grid.ofRows
private theorem box23926_9_gram2_left_eq : splitChild? row23926Orientation.signs box23926_9_gram2_run0 0 0 0 5 (188549922016006) false = box23926_9_gram2_left := by decide +kernel

private def box23926_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_9_gram2_run0 0 0 0 5 (188549922016006) true).map Grid.toRows)
private def box23926_9_gram2_right : Option (Grid 12) := box23926_9_gram2_rightRows.map Grid.ofRows
private theorem box23926_9_gram2_right_eq : splitChild? row23926Orientation.signs box23926_9_gram2_run0 0 0 0 5 (188549922016006) true = box23926_9_gram2_right := by decide +kernel

private def box23926_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_9_gram2_left.bind (run row23926Orientation.signs 32 0x73b8b732406164b073b8b352b732321073b8b732406173b861b5b352b152b73264b02130321073b8b352b732406164b02130321073b861b5b152b732406164b0213073b8b352b7324061321061b5b352b15264b021303210213032102130321076b2406121606150213032107385b052605221505310))).map Grid.toRows)
private def box23926_9_gram3_run0 : Option (Grid 12) := box23926_9_gram3_run0Rows.map Grid.ofRows
private theorem box23926_9_gram3_run0_eq : (box23926_9_gram2_left.bind (run row23926Orientation.signs 32 0x73b8b732406164b073b8b352b732321073b8b732406173b861b5b352b152b73264b02130321073b8b352b732406164b02130321073b861b5b152b732406164b0213073b8b352b7324061321061b5b352b15264b021303210213032102130321076b2406121606150213032107385b052605221505310)) = box23926_9_gram3_run0 := by decide +kernel

private def box23926_9_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_9_gram3_run0.bind (run row23926Orientation.signs 27 0x73b8b732406164b073b8b352b732321073b8b732406173b861b5b352b152b73264b02130321073b8b352b732406164b02130321073b8))).map Grid.toRows)
private def box23926_9_gram3_run32 : Option (Grid 12) := box23926_9_gram3_run32Rows.map Grid.ofRows
private theorem box23926_9_gram3_run32_eq : (box23926_9_gram3_run0.bind (run row23926Orientation.signs 27 0x73b8b732406164b073b8b352b732321073b8b732406173b861b5b352b152b73264b02130321073b8b352b732406164b02130321073b8)) = box23926_9_gram3_run32 := by decide +kernel

private theorem box23926_9_gram3_run : box23926_9_gram2_left.bind (run row23926Orientation.signs 59 0x73b8b732406164b073b8b352b732321073b8b732406173b861b5b352b152b73264b02130321073b8b352b732406164b02130321073b861b5b152b732406164b0213073b8b352b7324061321061b5b352b15264b021303210213032102130321076b2406121606150213032107385b052605221505310) = box23926_9_gram3_run32 :=
  run_from_eq row23926Orientation.signs 32 27 0x73b8b732406164b073b8b352b732321073b8b732406173b861b5b352b152b73264b02130321073b8b352b732406164b02130321073b861b5b152b732406164b0213073b8b352b7324061321061b5b352b15264b021303210213032102130321076b2406121606150213032107385b052605221505310 box23926_9_gram3_run0_eq (box23926_9_gram3_run32_eq)

private def box23926_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_9_gram3_run32 0 0 0 5 (178714326013156) false).map Grid.toRows)
private def box23926_9_gram3_left : Option (Grid 12) := box23926_9_gram3_leftRows.map Grid.ofRows
private theorem box23926_9_gram3_left_eq : splitChild? row23926Orientation.signs box23926_9_gram3_run32 0 0 0 5 (178714326013156) false = box23926_9_gram3_left := by decide +kernel

private def box23926_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_9_gram3_run32 0 0 0 5 (178714326013156) true).map Grid.toRows)
private def box23926_9_gram3_right : Option (Grid 12) := box23926_9_gram3_rightRows.map Grid.ofRows
private theorem box23926_9_gram3_right_eq : splitChild? row23926Orientation.signs box23926_9_gram3_run32 0 0 0 5 (178714326013156) true = box23926_9_gram3_right := by decide +kernel

private def box23926_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_9_gram3_left.bind (run row23926Orientation.signs 32 0xb0727042b740742074a994a7b76597a49753705375324061405164b042b094607420321073b895b673859053705354b2b3526152b73275325432406164b042b0b960956021602130321073b873859053b3526152b0526052b73221505310))).map Grid.toRows)
private def box23926_9_gram4_run0 : Option (Grid 12) := box23926_9_gram4_run0Rows.map Grid.ofRows
private theorem box23926_9_gram4_run0_eq : (box23926_9_gram3_left.bind (run row23926Orientation.signs 32 0xb0727042b740742074a994a7b76597a49753705375324061405164b042b094607420321073b895b673859053705354b2b3526152b73275325432406164b042b0b960956021602130321073b873859053b3526152b0526052b73221505310)) = box23926_9_gram4_run0 := by decide +kernel

private def box23926_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_9_gram4_run0.bind (run row23926Orientation.signs 15 0xb0727042b740742074a994a7b76597a49753705375324061405164b042b0))).map Grid.toRows)
private def box23926_9_gram4_run32 : Option (Grid 12) := box23926_9_gram4_run32Rows.map Grid.ofRows
private theorem box23926_9_gram4_run32_eq : (box23926_9_gram4_run0.bind (run row23926Orientation.signs 15 0xb0727042b740742074a994a7b76597a49753705375324061405164b042b0)) = box23926_9_gram4_run32 := by decide +kernel

private theorem box23926_9_gram4_run : box23926_9_gram3_left.bind (run row23926Orientation.signs 47 0xb0727042b740742074a994a7b76597a49753705375324061405164b042b094607420321073b895b673859053705354b2b3526152b73275325432406164b042b0b960956021602130321073b873859053b3526152b0526052b73221505310) = box23926_9_gram4_run32 :=
  run_from_eq row23926Orientation.signs 32 15 0xb0727042b740742074a994a7b76597a49753705375324061405164b042b094607420321073b895b673859053705354b2b3526152b73275325432406164b042b0b960956021602130321073b873859053b3526152b0526052b73221505310 box23926_9_gram4_run0_eq (box23926_9_gram4_run32_eq)

def box23926_9_gram4 : Tree 12 := .close 47 0xb0727042b740742074a994a7b76597a49753705375324061405164b042b094607420321073b895b673859053705354b2b3526152b73275325432406164b042b0b960956021602130321073b873859053b3526152b0526052b73221505310
private theorem box23926_9_gram4_checked : box23926_9_gram4.checkToFrom row23926Orientation.signs (fun _ => false) box23926_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box23926_9_gram4_run (by decide +kernel)

private def box23926_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_9_gram3_right.bind (run row23926Orientation.signs 32 0x739697a476a4a693a372764264b0a2b09460ba40a3b9a0b974a973b894a7a39597a497539053a543a072b732a5327532a2b09460ba40742074a973b895b697a4a0949753a0b2a072b7327532406194b064b042b0b960742073b873859053a243b352b732753243614061435164b042b06310321073b895b661b57385a39454b243b25462b352b152b73270324361406194b064b042b0b960b16021606310321073b8b3526152b0526052b73221505310))).map Grid.toRows)
private def box23926_9_gram5_run0 : Option (Grid 12) := box23926_9_gram5_run0Rows.map Grid.ofRows
private theorem box23926_9_gram5_run0_eq : (box23926_9_gram3_right.bind (run row23926Orientation.signs 32 0x739697a476a4a693a372764264b0a2b09460ba40a3b9a0b974a973b894a7a39597a497539053a543a072b732a5327532a2b09460ba40742074a973b895b697a4a0949753a0b2a072b7327532406194b064b042b0b960742073b873859053a243b352b732753243614061435164b042b06310321073b895b661b57385a39454b243b25462b352b152b73270324361406194b064b042b0b960b16021606310321073b8b3526152b0526052b73221505310)) = box23926_9_gram5_run0 := by decide +kernel

private def box23926_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_9_gram5_run0.bind (run row23926Orientation.signs 32 0x739697a476a4a693a372764264b0a2b09460ba40a3b9a0b974a973b894a7a39597a497539053a543a072b732a5327532a2b09460ba40742074a973b895b697a4a0949753a0b2a072b7327532406194b064b042b0b960742073b873859053a243b352b732753243614061435164b042b0))).map Grid.toRows)
private def box23926_9_gram5_run32 : Option (Grid 12) := box23926_9_gram5_run32Rows.map Grid.ofRows
private theorem box23926_9_gram5_run32_eq : (box23926_9_gram5_run0.bind (run row23926Orientation.signs 32 0x739697a476a4a693a372764264b0a2b09460ba40a3b9a0b974a973b894a7a39597a497539053a543a072b732a5327532a2b09460ba40742074a973b895b697a4a0949753a0b2a072b7327532406194b064b042b0b960742073b873859053a243b352b732753243614061435164b042b0)) = box23926_9_gram5_run32 := by decide +kernel

private def box23926_9_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_9_gram5_run32.bind (run row23926Orientation.signs 24 0x739697a476a4a693a372764264b0a2b09460ba40a3b9a0b974a973b894a7a39597a497539053a543a072b732a5327532))).map Grid.toRows)
private def box23926_9_gram5_run64 : Option (Grid 12) := box23926_9_gram5_run64Rows.map Grid.ofRows
private theorem box23926_9_gram5_run64_eq : (box23926_9_gram5_run32.bind (run row23926Orientation.signs 24 0x739697a476a4a693a372764264b0a2b09460ba40a3b9a0b974a973b894a7a39597a497539053a543a072b732a5327532)) = box23926_9_gram5_run64 := by decide +kernel

private theorem box23926_9_gram5_run : box23926_9_gram3_right.bind (run row23926Orientation.signs 88 0x739697a476a4a693a372764264b0a2b09460ba40a3b9a0b974a973b894a7a39597a497539053a543a072b732a5327532a2b09460ba40742074a973b895b697a4a0949753a0b2a072b7327532406194b064b042b0b960742073b873859053a243b352b732753243614061435164b042b06310321073b895b661b57385a39454b243b25462b352b152b73270324361406194b064b042b0b960b16021606310321073b8b3526152b0526052b73221505310) = box23926_9_gram5_run64 :=
  run_from_eq row23926Orientation.signs 32 56 0x739697a476a4a693a372764264b0a2b09460ba40a3b9a0b974a973b894a7a39597a497539053a543a072b732a5327532a2b09460ba40742074a973b895b697a4a0949753a0b2a072b7327532406194b064b042b0b960742073b873859053a243b352b732753243614061435164b042b06310321073b895b661b57385a39454b243b25462b352b152b73270324361406194b064b042b0b960b16021606310321073b8b3526152b0526052b73221505310 box23926_9_gram5_run0_eq (run_from_eq row23926Orientation.signs 32 24 0x739697a476a4a693a372764264b0a2b09460ba40a3b9a0b974a973b894a7a39597a497539053a543a072b732a5327532a2b09460ba40742074a973b895b697a4a0949753a0b2a072b7327532406194b064b042b0b960742073b873859053a243b352b732753243614061435164b042b0 box23926_9_gram5_run32_eq (box23926_9_gram5_run64_eq))

def box23926_9_gram5 : Tree 12 := .close 88 0x739697a476a4a693a372764264b0a2b09460ba40a3b9a0b974a973b894a7a39597a497539053a543a072b732a5327532a2b09460ba40742074a973b895b697a4a0949753a0b2a072b7327532406194b064b042b0b960742073b873859053a243b352b732753243614061435164b042b06310321073b895b661b57385a39454b243b25462b352b152b73270324361406194b064b042b0b960b16021606310321073b8b3526152b0526052b73221505310
private theorem box23926_9_gram5_checked : box23926_9_gram5.checkToFrom row23926Orientation.signs (fun _ => false) box23926_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box23926_9_gram5_run (by decide +kernel)

def box23926_9_gram3 : Tree 12 := .split 59 0x73b8b732406164b073b8b352b732321073b8b732406173b861b5b352b152b73264b02130321073b8b352b732406164b02130321073b861b5b152b732406164b0213073b8b352b7324061321061b5b352b15264b021303210213032102130321076b2406121606150213032107385b052605221505310 0 5 (178714326013156) box23926_9_gram4 box23926_9_gram5
private theorem box23926_9_gram3_checked : box23926_9_gram3.checkToFrom row23926Orientation.signs (fun _ => false) box23926_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box23926_9_gram3_run box23926_9_gram3_left_eq box23926_9_gram3_right_eq box23926_9_gram4_checked box23926_9_gram5_checked

private def box23926_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_9_gram2_right.bind (run row23926Orientation.signs 22 0x42b054b2406164b042b0406164b0321061b521b55462b152406164b042b0b16021607385b052605221505310))).map Grid.toRows)
private def box23926_9_gram6_run0 : Option (Grid 12) := box23926_9_gram6_run0Rows.map Grid.ofRows
private theorem box23926_9_gram6_run0_eq : (box23926_9_gram2_right.bind (run row23926Orientation.signs 22 0x42b054b2406164b042b0406164b0321061b521b55462b152406164b042b0b16021607385b052605221505310)) = box23926_9_gram6_run0 := by decide +kernel

private theorem box23926_9_gram6_run : box23926_9_gram2_right.bind (run row23926Orientation.signs 22 0x42b054b2406164b042b0406164b0321061b521b55462b152406164b042b0b16021607385b052605221505310) = box23926_9_gram6_run0 :=
  box23926_9_gram6_run0_eq

private def box23926_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_9_gram6_run0 0 0 0 5 (198385518018856) false).map Grid.toRows)
private def box23926_9_gram6_left : Option (Grid 12) := box23926_9_gram6_leftRows.map Grid.ofRows
private theorem box23926_9_gram6_left_eq : splitChild? row23926Orientation.signs box23926_9_gram6_run0 0 0 0 5 (198385518018856) false = box23926_9_gram6_left := by decide +kernel

private def box23926_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_9_gram6_run0 0 0 0 5 (198385518018856) true).map Grid.toRows)
private def box23926_9_gram6_right : Option (Grid 12) := box23926_9_gram6_rightRows.map Grid.ofRows
private theorem box23926_9_gram6_right_eq : splitChild? row23926Orientation.signs box23926_9_gram6_run0 0 0 0 5 (198385518018856) true = box23926_9_gram6_right := by decide +kernel

private def box23926_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_9_gram6_left.bind (run row23926Orientation.signs 32 0x32a773a5a395a3759562a5327532a2b092b0b9a0b960ba4092baa5b9a0b973b873a5b795a3959043a0729562a2b092b0b9a094a0b960ba4092baa5b9a0b997a59043a0729562a532a2b094a0ba40a34092baa5b9a3b9a0b9a072ba40a543a243a07243614061435164b0a2b0ba40a3b9a0b9a39554b2a0b2a07242b0ba40a543a243a0b2a0724061435164b0a394a24354b2b35243614061435194b064b042b06310321092b661b5a5b4a394ba6454b2b152703243614061432194b064b092b042b0b960b16021606310321061b5b152b052605221505310))).map Grid.toRows)
private def box23926_9_gram7_run0 : Option (Grid 12) := box23926_9_gram7_run0Rows.map Grid.ofRows
private theorem box23926_9_gram7_run0_eq : (box23926_9_gram6_left.bind (run row23926Orientation.signs 32 0x32a773a5a395a3759562a5327532a2b092b0b9a0b960ba4092baa5b9a0b973b873a5b795a3959043a0729562a2b092b0b9a094a0b960ba4092baa5b9a0b997a59043a0729562a532a2b094a0ba40a34092baa5b9a3b9a0b9a072ba40a543a243a07243614061435164b0a2b0ba40a3b9a0b9a39554b2a0b2a07242b0ba40a543a243a0b2a0724061435164b0a394a24354b2b35243614061435194b064b042b06310321092b661b5a5b4a394ba6454b2b152703243614061432194b064b092b042b0b960b16021606310321061b5b152b052605221505310)) = box23926_9_gram7_run0 := by decide +kernel

private def box23926_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_9_gram7_run0.bind (run row23926Orientation.signs 32 0x32a773a5a395a3759562a5327532a2b092b0b9a0b960ba4092baa5b9a0b973b873a5b795a3959043a0729562a2b092b0b9a094a0b960ba4092baa5b9a0b997a59043a0729562a532a2b094a0ba40a34092baa5b9a3b9a0b9a072ba40a543a243a07243614061435164b0a2b0ba40a3b9a0b9a39554b2a0b2a07242b0ba40a543a243a0b2a0724061435164b0a394a24354b2b35243614061))).map Grid.toRows)
private def box23926_9_gram7_run32 : Option (Grid 12) := box23926_9_gram7_run32Rows.map Grid.ofRows
private theorem box23926_9_gram7_run32_eq : (box23926_9_gram7_run0.bind (run row23926Orientation.signs 32 0x32a773a5a395a3759562a5327532a2b092b0b9a0b960ba4092baa5b9a0b973b873a5b795a3959043a0729562a2b092b0b9a094a0b960ba4092baa5b9a0b997a59043a0729562a532a2b094a0ba40a34092baa5b9a3b9a0b9a072ba40a543a243a07243614061435164b0a2b0ba40a3b9a0b9a39554b2a0b2a07242b0ba40a543a243a0b2a0724061435164b0a394a24354b2b35243614061)) = box23926_9_gram7_run32 := by decide +kernel

private def box23926_9_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_9_gram7_run32.bind (run row23926Orientation.signs 32 0x32a773a5a395a3759562a5327532a2b092b0b9a0b960ba4092baa5b9a0b973b873a5b795a3959043a0729562a2b092b0b9a094a0b960ba4092baa5b9a0b997a59043a0729562a532a2b094a0ba40a34092baa5b9a3b9a0b9))).map Grid.toRows)
private def box23926_9_gram7_run64 : Option (Grid 12) := box23926_9_gram7_run64Rows.map Grid.ofRows
private theorem box23926_9_gram7_run64_eq : (box23926_9_gram7_run32.bind (run row23926Orientation.signs 32 0x32a773a5a395a3759562a5327532a2b092b0b9a0b960ba4092baa5b9a0b973b873a5b795a3959043a0729562a2b092b0b9a094a0b960ba4092baa5b9a0b997a59043a0729562a532a2b094a0ba40a34092baa5b9a3b9a0b9)) = box23926_9_gram7_run64 := by decide +kernel

private def box23926_9_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_9_gram7_run64.bind (run row23926Orientation.signs 12 0x32a773a5a395a3759562a5327532a2b092b0b9a0b960ba40))).map Grid.toRows)
private def box23926_9_gram7_run96 : Option (Grid 12) := box23926_9_gram7_run96Rows.map Grid.ofRows
private theorem box23926_9_gram7_run96_eq : (box23926_9_gram7_run64.bind (run row23926Orientation.signs 12 0x32a773a5a395a3759562a5327532a2b092b0b9a0b960ba40)) = box23926_9_gram7_run96 := by decide +kernel

private theorem box23926_9_gram7_run : box23926_9_gram6_left.bind (run row23926Orientation.signs 108 0x32a773a5a395a3759562a5327532a2b092b0b9a0b960ba4092baa5b9a0b973b873a5b795a3959043a0729562a2b092b0b9a094a0b960ba4092baa5b9a0b997a59043a0729562a532a2b094a0ba40a34092baa5b9a3b9a0b9a072ba40a543a243a07243614061435164b0a2b0ba40a3b9a0b9a39554b2a0b2a07242b0ba40a543a243a0b2a0724061435164b0a394a24354b2b35243614061435194b064b042b06310321092b661b5a5b4a394ba6454b2b152703243614061432194b064b092b042b0b960b16021606310321061b5b152b052605221505310) = box23926_9_gram7_run96 :=
  run_from_eq row23926Orientation.signs 32 76 0x32a773a5a395a3759562a5327532a2b092b0b9a0b960ba4092baa5b9a0b973b873a5b795a3959043a0729562a2b092b0b9a094a0b960ba4092baa5b9a0b997a59043a0729562a532a2b094a0ba40a34092baa5b9a3b9a0b9a072ba40a543a243a07243614061435164b0a2b0ba40a3b9a0b9a39554b2a0b2a07242b0ba40a543a243a0b2a0724061435164b0a394a24354b2b35243614061435194b064b042b06310321092b661b5a5b4a394ba6454b2b152703243614061432194b064b092b042b0b960b16021606310321061b5b152b052605221505310 box23926_9_gram7_run0_eq (run_from_eq row23926Orientation.signs 32 44 0x32a773a5a395a3759562a5327532a2b092b0b9a0b960ba4092baa5b9a0b973b873a5b795a3959043a0729562a2b092b0b9a094a0b960ba4092baa5b9a0b997a59043a0729562a532a2b094a0ba40a34092baa5b9a3b9a0b9a072ba40a543a243a07243614061435164b0a2b0ba40a3b9a0b9a39554b2a0b2a07242b0ba40a543a243a0b2a0724061435164b0a394a24354b2b35243614061 box23926_9_gram7_run32_eq (run_from_eq row23926Orientation.signs 32 12 0x32a773a5a395a3759562a5327532a2b092b0b9a0b960ba4092baa5b9a0b973b873a5b795a3959043a0729562a2b092b0b9a094a0b960ba4092baa5b9a0b997a59043a0729562a532a2b094a0ba40a34092baa5b9a3b9a0b9 box23926_9_gram7_run64_eq (box23926_9_gram7_run96_eq)))

def box23926_9_gram7 : Tree 12 := .close 108 0x32a773a5a395a3759562a5327532a2b092b0b9a0b960ba4092baa5b9a0b973b873a5b795a3959043a0729562a2b092b0b9a094a0b960ba4092baa5b9a0b997a59043a0729562a532a2b094a0ba40a34092baa5b9a3b9a0b9a072ba40a543a243a07243614061435164b0a2b0ba40a3b9a0b9a39554b2a0b2a07242b0ba40a543a243a0b2a0724061435164b0a394a24354b2b35243614061435194b064b042b06310321092b661b5a5b4a394ba6454b2b152703243614061432194b064b092b042b0b960b16021606310321061b5b152b052605221505310
private theorem box23926_9_gram7_checked : box23926_9_gram7.checkToFrom row23926Orientation.signs (fun _ => false) box23926_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box23926_9_gram7_run (by decide +kernel)

private def box23926_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_9_gram6_right.bind (run row23926Orientation.signs 32 0xb92092ba90bab0a99043a0b2a2b092b0b9a094a043a0ba90b960ba40a3b9a0b990a49043a0b2435194a09460ba40b340a0b954b2a0b24061435164b042b0ba40a0b954b2a0b2ba40a0b2406164b042b0ba40a243a0b2a372a072b3524061435164b042b061b57385a24354b2a372b152753270324061435164b042b0321061b521b5ba64a24354b2a372b1524361406164b042b0b960b16021606310321061b57385a243a372b152b0526052435121505310))).map Grid.toRows)
private def box23926_9_gram8_run0 : Option (Grid 12) := box23926_9_gram8_run0Rows.map Grid.ofRows
private theorem box23926_9_gram8_run0_eq : (box23926_9_gram6_right.bind (run row23926Orientation.signs 32 0xb92092ba90bab0a99043a0b2a2b092b0b9a094a043a0ba90b960ba40a3b9a0b990a49043a0b2435194a09460ba40b340a0b954b2a0b24061435164b042b0ba40a0b954b2a0b2ba40a0b2406164b042b0ba40a243a0b2a372a072b3524061435164b042b061b57385a24354b2a372b152753270324061435164b042b0321061b521b5ba64a24354b2a372b1524361406164b042b0b960b16021606310321061b57385a243a372b152b0526052435121505310)) = box23926_9_gram8_run0 := by decide +kernel

private def box23926_9_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_9_gram8_run0.bind (run row23926Orientation.signs 32 0xb92092ba90bab0a99043a0b2a2b092b0b9a094a043a0ba90b960ba40a3b9a0b990a49043a0b2435194a09460ba40b340a0b954b2a0b24061435164b042b0ba40a0b954b2a0b2ba40a0b2406164b042b0ba40a243a0b2a372a072b3524061435164b042b061b57385a24354b2a372b1527532))).map Grid.toRows)
private def box23926_9_gram8_run32 : Option (Grid 12) := box23926_9_gram8_run32Rows.map Grid.ofRows
private theorem box23926_9_gram8_run32_eq : (box23926_9_gram8_run0.bind (run row23926Orientation.signs 32 0xb92092ba90bab0a99043a0b2a2b092b0b9a094a043a0ba90b960ba40a3b9a0b990a49043a0b2435194a09460ba40b340a0b954b2a0b24061435164b042b0ba40a0b954b2a0b2ba40a0b2406164b042b0ba40a243a0b2a372a072b3524061435164b042b061b57385a24354b2a372b1527532)) = box23926_9_gram8_run32 := by decide +kernel

private def box23926_9_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_9_gram8_run32.bind (run row23926Orientation.signs 25 0xb92092ba90bab0a99043a0b2a2b092b0b9a094a043a0ba90b960ba40a3b9a0b990a49043a0b2435194a09460ba40b340a0b9))).map Grid.toRows)
private def box23926_9_gram8_run64 : Option (Grid 12) := box23926_9_gram8_run64Rows.map Grid.ofRows
private theorem box23926_9_gram8_run64_eq : (box23926_9_gram8_run32.bind (run row23926Orientation.signs 25 0xb92092ba90bab0a99043a0b2a2b092b0b9a094a043a0ba90b960ba40a3b9a0b990a49043a0b2435194a09460ba40b340a0b9)) = box23926_9_gram8_run64 := by decide +kernel

private theorem box23926_9_gram8_run : box23926_9_gram6_right.bind (run row23926Orientation.signs 89 0xb92092ba90bab0a99043a0b2a2b092b0b9a094a043a0ba90b960ba40a3b9a0b990a49043a0b2435194a09460ba40b340a0b954b2a0b24061435164b042b0ba40a0b954b2a0b2ba40a0b2406164b042b0ba40a243a0b2a372a072b3524061435164b042b061b57385a24354b2a372b152753270324061435164b042b0321061b521b5ba64a24354b2a372b1524361406164b042b0b960b16021606310321061b57385a243a372b152b0526052435121505310) = box23926_9_gram8_run64 :=
  run_from_eq row23926Orientation.signs 32 57 0xb92092ba90bab0a99043a0b2a2b092b0b9a094a043a0ba90b960ba40a3b9a0b990a49043a0b2435194a09460ba40b340a0b954b2a0b24061435164b042b0ba40a0b954b2a0b2ba40a0b2406164b042b0ba40a243a0b2a372a072b3524061435164b042b061b57385a24354b2a372b152753270324061435164b042b0321061b521b5ba64a24354b2a372b1524361406164b042b0b960b16021606310321061b57385a243a372b152b0526052435121505310 box23926_9_gram8_run0_eq (run_from_eq row23926Orientation.signs 32 25 0xb92092ba90bab0a99043a0b2a2b092b0b9a094a043a0ba90b960ba40a3b9a0b990a49043a0b2435194a09460ba40b340a0b954b2a0b24061435164b042b0ba40a0b954b2a0b2ba40a0b2406164b042b0ba40a243a0b2a372a072b3524061435164b042b061b57385a24354b2a372b1527532 box23926_9_gram8_run32_eq (box23926_9_gram8_run64_eq))

def box23926_9_gram8 : Tree 12 := .close 89 0xb92092ba90bab0a99043a0b2a2b092b0b9a094a043a0ba90b960ba40a3b9a0b990a49043a0b2435194a09460ba40b340a0b954b2a0b24061435164b042b0ba40a0b954b2a0b2ba40a0b2406164b042b0ba40a243a0b2a372a072b3524061435164b042b061b57385a24354b2a372b152753270324061435164b042b0321061b521b5ba64a24354b2a372b1524361406164b042b0b960b16021606310321061b57385a243a372b152b0526052435121505310
private theorem box23926_9_gram8_checked : box23926_9_gram8.checkToFrom row23926Orientation.signs (fun _ => false) box23926_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box23926_9_gram8_run (by decide +kernel)

def box23926_9_gram6 : Tree 12 := .split 22 0x42b054b2406164b042b0406164b0321061b521b55462b152406164b042b0b16021607385b052605221505310 0 5 (198385518018856) box23926_9_gram7 box23926_9_gram8
private theorem box23926_9_gram6_checked : box23926_9_gram6.checkToFrom row23926Orientation.signs (fun _ => false) box23926_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box23926_9_gram6_run box23926_9_gram6_left_eq box23926_9_gram6_right_eq box23926_9_gram7_checked box23926_9_gram8_checked

def box23926_9_gram2 : Tree 12 := .split 1 0xb051 0 5 (188549922016006) box23926_9_gram3 box23926_9_gram6
private theorem box23926_9_gram2_checked : box23926_9_gram2.checkToFrom row23926Orientation.signs (fun _ => false) box23926_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box23926_9_gram2_run box23926_9_gram2_left_eq box23926_9_gram2_right_eq box23926_9_gram3_checked box23926_9_gram6_checked

def box23926_9_gram0 : Tree 12 := .split 9 0x502121303210b1522130321042b621602130 0 5 (168878730010306) box23926_9_gram1 box23926_9_gram2
private theorem box23926_9_gram0_checked : box23926_9_gram0.checkToFrom row23926Orientation.signs (fun _ => false) box23926_9_start = true :=
  Tree.checkToFrom_split_eq box23926_9_gram0_run box23926_9_gram0_left_eq box23926_9_gram0_right_eq box23926_9_gram1_checked box23926_9_gram2_checked

def box23926_9 : CoherenceTree 12 := .box box23926_9_gram0

theorem box23926_9_checked : box23926_9.withAngles row23926Pattern row23926Orientation.signs row23926Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23926Pattern) (s := row23926Orientation.signs) (cuts := row23926Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box23926_9_gram0)
    box23926_9_start_eq box23926_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
