module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box13.Bounds

/-! # Gram checks for row 22706 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22706_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram47_right.bind (run row22706Orientation.signs 6 0x8073a64070a4a051a754a154))).map Grid.toRows)
private def box22706_13_gram59_run0 : Option (Grid 12) := box22706_13_gram59_run0Rows.map Grid.ofRows
private theorem box22706_13_gram59_run0_eq : (box22706_13_gram47_right.bind (run row22706Orientation.signs 6 0x8073a64070a4a051a754a154)) = box22706_13_gram59_run0 := by decide +kernel

private theorem box22706_13_gram59_run : box22706_13_gram47_right.bind (run row22706Orientation.signs 6 0x8073a64070a4a051a754a154) = box22706_13_gram59_run0 :=
  box22706_13_gram59_run0_eq

private def box22706_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram59_run0 0 0 0 5 (200919752232830) false).map Grid.toRows)
private def box22706_13_gram59_left : Option (Grid 12) := box22706_13_gram59_leftRows.map Grid.ofRows
private theorem box22706_13_gram59_left_eq : splitChild? row22706Orientation.signs box22706_13_gram59_run0 0 0 0 5 (200919752232830) false = box22706_13_gram59_left := by decide +kernel

private def box22706_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram59_run0 0 0 0 5 (200919752232830) true).map Grid.toRows)
private def box22706_13_gram59_right : Option (Grid 12) := box22706_13_gram59_rightRows.map Grid.ofRows
private theorem box22706_13_gram59_right_eq : splitChild? row22706Orientation.signs box22706_13_gram59_run0 0 0 0 5 (200919752232830) true = box22706_13_gram59_right := by decide +kernel

private def box22706_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram59_left.bind (run row22706Orientation.signs 32 0xb296b083b3a2b0a2b4a0b940b296b083b3a2b4a0b940b296b064b083b3a2b940b4a06490b296b064b083b3a26052b9a0b4a064906540b296b064b083b3a26052b9a0b4a064906540b296b064b083b3a26052b9a0b4a06540b296b064b9a0b4a06490b083b3a2b0a26052b2a6b054b4a092a0a6406540b4a5b583b083a2538053b3a2753285716490a9403210b2a671a4a2536052a3517351a051405185313250215065405310))).map Grid.toRows)
private def box22706_13_gram60_run0 : Option (Grid 12) := box22706_13_gram60_run0Rows.map Grid.ofRows
private theorem box22706_13_gram60_run0_eq : (box22706_13_gram59_left.bind (run row22706Orientation.signs 32 0xb296b083b3a2b0a2b4a0b940b296b083b3a2b4a0b940b296b064b083b3a2b940b4a06490b296b064b083b3a26052b9a0b4a064906540b296b064b083b3a26052b9a0b4a064906540b296b064b083b3a26052b9a0b4a06540b296b064b9a0b4a06490b083b3a2b0a26052b2a6b054b4a092a0a6406540b4a5b583b083a2538053b3a2753285716490a9403210b2a671a4a2536052a3517351a051405185313250215065405310)) = box22706_13_gram60_run0 := by decide +kernel

private def box22706_13_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram60_run0.bind (run row22706Orientation.signs 32 0xb296b083b3a2b0a2b4a0b940b296b083b3a2b4a0b940b296b064b083b3a2b940b4a06490b296b064b083b3a26052b9a0b4a064906540b296b064b083b3a26052b9a0b4a064906540b296b064b083b3a26052b9a0b4a06540b296b064b9a0b4a06490b083b3a2))).map Grid.toRows)
private def box22706_13_gram60_run32 : Option (Grid 12) := box22706_13_gram60_run32Rows.map Grid.ofRows
private theorem box22706_13_gram60_run32_eq : (box22706_13_gram60_run0.bind (run row22706Orientation.signs 32 0xb296b083b3a2b0a2b4a0b940b296b083b3a2b4a0b940b296b064b083b3a2b940b4a06490b296b064b083b3a26052b9a0b4a064906540b296b064b083b3a26052b9a0b4a064906540b296b064b083b3a26052b9a0b4a06540b296b064b9a0b4a06490b083b3a2)) = box22706_13_gram60_run32 := by decide +kernel

private def box22706_13_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram60_run32.bind (run row22706Orientation.signs 19 0xb296b083b3a2b0a2b4a0b940b296b083b3a2b4a0b940b296b064b083b3a2b940b4a06490b296))).map Grid.toRows)
private def box22706_13_gram60_run64 : Option (Grid 12) := box22706_13_gram60_run64Rows.map Grid.ofRows
private theorem box22706_13_gram60_run64_eq : (box22706_13_gram60_run32.bind (run row22706Orientation.signs 19 0xb296b083b3a2b0a2b4a0b940b296b083b3a2b4a0b940b296b064b083b3a2b940b4a06490b296)) = box22706_13_gram60_run64 := by decide +kernel

private theorem box22706_13_gram60_run : box22706_13_gram59_left.bind (run row22706Orientation.signs 83 0xb296b083b3a2b0a2b4a0b940b296b083b3a2b4a0b940b296b064b083b3a2b940b4a06490b296b064b083b3a26052b9a0b4a064906540b296b064b083b3a26052b9a0b4a064906540b296b064b083b3a26052b9a0b4a06540b296b064b9a0b4a06490b083b3a2b0a26052b2a6b054b4a092a0a6406540b4a5b583b083a2538053b3a2753285716490a9403210b2a671a4a2536052a3517351a051405185313250215065405310) = box22706_13_gram60_run64 :=
  run_from_eq row22706Orientation.signs 32 51 0xb296b083b3a2b0a2b4a0b940b296b083b3a2b4a0b940b296b064b083b3a2b940b4a06490b296b064b083b3a26052b9a0b4a064906540b296b064b083b3a26052b9a0b4a064906540b296b064b083b3a26052b9a0b4a06540b296b064b9a0b4a06490b083b3a2b0a26052b2a6b054b4a092a0a6406540b4a5b583b083a2538053b3a2753285716490a9403210b2a671a4a2536052a3517351a051405185313250215065405310 box22706_13_gram60_run0_eq (run_from_eq row22706Orientation.signs 32 19 0xb296b083b3a2b0a2b4a0b940b296b083b3a2b4a0b940b296b064b083b3a2b940b4a06490b296b064b083b3a26052b9a0b4a064906540b296b064b083b3a26052b9a0b4a064906540b296b064b083b3a26052b9a0b4a06540b296b064b9a0b4a06490b083b3a2 box22706_13_gram60_run32_eq (box22706_13_gram60_run64_eq))

private def box22706_13_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram60_run64 0 0 4 5 (108042922162158) false).map Grid.toRows)
private def box22706_13_gram60_left : Option (Grid 12) := box22706_13_gram60_leftRows.map Grid.ofRows
private theorem box22706_13_gram60_left_eq : splitChild? row22706Orientation.signs box22706_13_gram60_run64 0 0 4 5 (108042922162158) false = box22706_13_gram60_left := by decide +kernel

private def box22706_13_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram60_run64 0 0 4 5 (108042922162158) true).map Grid.toRows)
private def box22706_13_gram60_right : Option (Grid 12) := box22706_13_gram60_rightRows.map Grid.ofRows
private theorem box22706_13_gram60_right_eq : splitChild? row22706Orientation.signs box22706_13_gram60_run64 0 0 4 5 (108042922162158) true = box22706_13_gram60_right := by decide +kernel

private def box22706_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram60_left.bind (run row22706Orientation.signs 32 0x21b881b7b187b29681b2b1a2b182b17282b1b781b271b721b940b296b1a2b172b072b781b271b4a0b940b296b083b3a2b1a2b072b781b4a0b940b296b283b083b3a2b1a2b0a2b4a0b940b296b083b3a2b0a2b9a0b4a092a0a940b296b06490a3b083a253b3a28271a351a051b9a0b4a092a071a470a4a754a154a0544051))).map Grid.toRows)
private def box22706_13_gram61_run0 : Option (Grid 12) := box22706_13_gram61_run0Rows.map Grid.ofRows
private theorem box22706_13_gram61_run0_eq : (box22706_13_gram60_left.bind (run row22706Orientation.signs 32 0x21b881b7b187b29681b2b1a2b182b17282b1b781b271b721b940b296b1a2b172b072b781b271b4a0b940b296b083b3a2b1a2b072b781b4a0b940b296b283b083b3a2b1a2b0a2b4a0b940b296b083b3a2b0a2b9a0b4a092a0a940b296b06490a3b083a253b3a28271a351a051b9a0b4a092a071a470a4a754a154a0544051)) = box22706_13_gram61_run0 := by decide +kernel

private def box22706_13_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram61_run0.bind (run row22706Orientation.signs 31 0x21b881b7b187b29681b2b1a2b182b17282b1b781b271b721b940b296b1a2b172b072b781b271b4a0b940b296b083b3a2b1a2b072b781b4a0b940b296b283))).map Grid.toRows)
private def box22706_13_gram61_run32 : Option (Grid 12) := box22706_13_gram61_run32Rows.map Grid.ofRows
private theorem box22706_13_gram61_run32_eq : (box22706_13_gram61_run0.bind (run row22706Orientation.signs 31 0x21b881b7b187b29681b2b1a2b182b17282b1b781b271b721b940b296b1a2b172b072b781b271b4a0b940b296b083b3a2b1a2b072b781b4a0b940b296b283)) = box22706_13_gram61_run32 := by decide +kernel

private theorem box22706_13_gram61_run : box22706_13_gram60_left.bind (run row22706Orientation.signs 63 0x21b881b7b187b29681b2b1a2b182b17282b1b781b271b721b940b296b1a2b172b072b781b271b4a0b940b296b083b3a2b1a2b072b781b4a0b940b296b283b083b3a2b1a2b0a2b4a0b940b296b083b3a2b0a2b9a0b4a092a0a940b296b06490a3b083a253b3a28271a351a051b9a0b4a092a071a470a4a754a154a0544051) = box22706_13_gram61_run32 :=
  run_from_eq row22706Orientation.signs 32 31 0x21b881b7b187b29681b2b1a2b182b17282b1b781b271b721b940b296b1a2b172b072b781b271b4a0b940b296b083b3a2b1a2b072b781b4a0b940b296b283b083b3a2b1a2b0a2b4a0b940b296b083b3a2b0a2b9a0b4a092a0a940b296b06490a3b083a253b3a28271a351a051b9a0b4a092a071a470a4a754a154a0544051 box22706_13_gram61_run0_eq (box22706_13_gram61_run32_eq)

def box22706_13_gram61 : Tree 12 := .close 63 0x21b881b7b187b29681b2b1a2b182b17282b1b781b271b721b940b296b1a2b172b072b781b271b4a0b940b296b083b3a2b1a2b072b781b4a0b940b296b283b083b3a2b1a2b0a2b4a0b940b296b083b3a2b0a2b9a0b4a092a0a940b296b06490a3b083a253b3a28271a351a051b9a0b4a092a071a470a4a754a154a0544051
private theorem box22706_13_gram61_checked : box22706_13_gram61.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram60_left = true :=
  Tree.checkToFrom_close_eq box22706_13_gram61_run (by decide +kernel)

private def box22706_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram60_right.bind (run row22706Orientation.signs 32 0xb064b083b382b4726472b372607276b182b1b781b2716490b296b1a561a5b17261726072605276b1b781b940b5406540b296b1a5b083b3a2b1a26172b07260726052764276b1b781b4a0b940b5406540b296b1a561a5b283b083b3a2b1a2b0a2a6b0b9a0b4a092a06490a940a640b5406540b29670a4b06490a3b283b083a253b3a260528271a351a051b9a0b4a092a064904250a9406540b29671a4a754a154a054b083b3a2b0a260524051b9406540))).map Grid.toRows)
private def box22706_13_gram62_run0 : Option (Grid 12) := box22706_13_gram62_run0Rows.map Grid.ofRows
private theorem box22706_13_gram62_run0_eq : (box22706_13_gram60_right.bind (run row22706Orientation.signs 32 0xb064b083b382b4726472b372607276b182b1b781b2716490b296b1a561a5b17261726072605276b1b781b940b5406540b296b1a5b083b3a2b1a26172b07260726052764276b1b781b4a0b940b5406540b296b1a561a5b283b083b3a2b1a2b0a2a6b0b9a0b4a092a06490a940a640b5406540b29670a4b06490a3b283b083a253b3a260528271a351a051b9a0b4a092a064904250a9406540b29671a4a754a154a054b083b3a2b0a260524051b9406540)) = box22706_13_gram62_run0 := by decide +kernel

private def box22706_13_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram62_run0.bind (run row22706Orientation.signs 32 0xb064b083b382b4726472b372607276b182b1b781b2716490b296b1a561a5b17261726072605276b1b781b940b5406540b296b1a5b083b3a2b1a26172b07260726052764276b1b781b4a0b940b5406540b296b1a561a5b283b083b3a2b1a2b0a2a6b0b9a0b4a092a06490a940a640b540))).map Grid.toRows)
private def box22706_13_gram62_run32 : Option (Grid 12) := box22706_13_gram62_run32Rows.map Grid.ofRows
private theorem box22706_13_gram62_run32_eq : (box22706_13_gram62_run0.bind (run row22706Orientation.signs 32 0xb064b083b382b4726472b372607276b182b1b781b2716490b296b1a561a5b17261726072605276b1b781b940b5406540b296b1a5b083b3a2b1a26172b07260726052764276b1b781b4a0b940b5406540b296b1a561a5b283b083b3a2b1a2b0a2a6b0b9a0b4a092a06490a940a640b540)) = box22706_13_gram62_run32 := by decide +kernel

private def box22706_13_gram62_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram62_run32.bind (run row22706Orientation.signs 24 0xb064b083b382b4726472b372607276b182b1b781b2716490b296b1a561a5b17261726072605276b1b781b940b5406540))).map Grid.toRows)
private def box22706_13_gram62_run64 : Option (Grid 12) := box22706_13_gram62_run64Rows.map Grid.ofRows
private theorem box22706_13_gram62_run64_eq : (box22706_13_gram62_run32.bind (run row22706Orientation.signs 24 0xb064b083b382b4726472b372607276b182b1b781b2716490b296b1a561a5b17261726072605276b1b781b940b5406540)) = box22706_13_gram62_run64 := by decide +kernel

private theorem box22706_13_gram62_run : box22706_13_gram60_right.bind (run row22706Orientation.signs 88 0xb064b083b382b4726472b372607276b182b1b781b2716490b296b1a561a5b17261726072605276b1b781b940b5406540b296b1a5b083b3a2b1a26172b07260726052764276b1b781b4a0b940b5406540b296b1a561a5b283b083b3a2b1a2b0a2a6b0b9a0b4a092a06490a940a640b5406540b29670a4b06490a3b283b083a253b3a260528271a351a051b9a0b4a092a064904250a9406540b29671a4a754a154a054b083b3a2b0a260524051b9406540) = box22706_13_gram62_run64 :=
  run_from_eq row22706Orientation.signs 32 56 0xb064b083b382b4726472b372607276b182b1b781b2716490b296b1a561a5b17261726072605276b1b781b940b5406540b296b1a5b083b3a2b1a26172b07260726052764276b1b781b4a0b940b5406540b296b1a561a5b283b083b3a2b1a2b0a2a6b0b9a0b4a092a06490a940a640b5406540b29670a4b06490a3b283b083a253b3a260528271a351a051b9a0b4a092a064904250a9406540b29671a4a754a154a054b083b3a2b0a260524051b9406540 box22706_13_gram62_run0_eq (run_from_eq row22706Orientation.signs 32 24 0xb064b083b382b4726472b372607276b182b1b781b2716490b296b1a561a5b17261726072605276b1b781b940b5406540b296b1a5b083b3a2b1a26172b07260726052764276b1b781b4a0b940b5406540b296b1a561a5b283b083b3a2b1a2b0a2a6b0b9a0b4a092a06490a940a640b540 box22706_13_gram62_run32_eq (box22706_13_gram62_run64_eq))

def box22706_13_gram62 : Tree 12 := .close 88 0xb064b083b382b4726472b372607276b182b1b781b2716490b296b1a561a5b17261726072605276b1b781b940b5406540b296b1a5b083b3a2b1a26172b07260726052764276b1b781b4a0b940b5406540b296b1a561a5b283b083b3a2b1a2b0a2a6b0b9a0b4a092a06490a940a640b5406540b29670a4b06490a3b283b083a253b3a260528271a351a051b9a0b4a092a064904250a9406540b29671a4a754a154a054b083b3a2b0a260524051b9406540
private theorem box22706_13_gram62_checked : box22706_13_gram62.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram60_right = true :=
  Tree.checkToFrom_close_eq box22706_13_gram62_run (by decide +kernel)

def box22706_13_gram60 : Tree 12 := .split 83 0xb296b083b3a2b0a2b4a0b940b296b083b3a2b4a0b940b296b064b083b3a2b940b4a06490b296b064b083b3a26052b9a0b4a064906540b296b064b083b3a26052b9a0b4a064906540b296b064b083b3a26052b9a0b4a06540b296b064b9a0b4a06490b083b3a2b0a26052b2a6b054b4a092a0a6406540b4a5b583b083a2538053b3a2753285716490a9403210b2a671a4a2536052a3517351a051405185313250215065405310 4 5 (108042922162158) box22706_13_gram61 box22706_13_gram62
private theorem box22706_13_gram60_checked : box22706_13_gram60.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram59_left = true :=
  Tree.checkToFrom_split_eq box22706_13_gram60_run box22706_13_gram60_left_eq box22706_13_gram60_right_eq box22706_13_gram61_checked box22706_13_gram62_checked

private def box22706_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram59_right.bind (run row22706Orientation.signs 27 0xb4a03210b583b083b3a2b2a6b4a5b5832153b3a28532753285718271a6403210b2a671a4a754a054a2537532a3514051325021505310))).map Grid.toRows)
private def box22706_13_gram63_run0 : Option (Grid 12) := box22706_13_gram63_run0Rows.map Grid.ofRows
private theorem box22706_13_gram63_run0_eq : (box22706_13_gram59_right.bind (run row22706Orientation.signs 27 0xb4a03210b583b083b3a2b2a6b4a5b5832153b3a28532753285718271a6403210b2a671a4a754a054a2537532a3514051325021505310)) = box22706_13_gram63_run0 := by decide +kernel

private theorem box22706_13_gram63_run : box22706_13_gram59_right.bind (run row22706Orientation.signs 27 0xb4a03210b583b083b3a2b2a6b4a5b5832153b3a28532753285718271a6403210b2a671a4a754a054a2537532a3514051325021505310) = box22706_13_gram63_run0 :=
  box22706_13_gram63_run0_eq

private def box22706_13_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram63_run0 0 0 4 5 (108042922162158) false).map Grid.toRows)
private def box22706_13_gram63_left : Option (Grid 12) := box22706_13_gram63_leftRows.map Grid.ofRows
private theorem box22706_13_gram63_left_eq : splitChild? row22706Orientation.signs box22706_13_gram63_run0 0 0 4 5 (108042922162158) false = box22706_13_gram63_left := by decide +kernel

private def box22706_13_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram63_run0 0 0 4 5 (108042922162158) true).map Grid.toRows)
private def box22706_13_gram63_right : Option (Grid 12) := box22706_13_gram63_rightRows.map Grid.ofRows
private theorem box22706_13_gram63_right_eq : splitChild? row22706Orientation.signs box22706_13_gram63_run0 0 0 4 5 (108042922162158) true = box22706_13_gram63_right := by decide +kernel

private def box22706_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram63_left.bind (run row22706Orientation.signs 32 0xb296b1a26172b07276b1b781b271b4a0b940b296b083b3a2b1a2b0a2617276b1b781b271b4a0b940b2966193b083b3a2b1a2b0a2b271b4a0b940b296b083b3a2b0a26352b4a0b9406540b296b083b3a2b0a2b781b9a0b4a0b296b083b3a2b1a2b0a2b9a0b296b083b3a2b0a2b9a0b296b083b3a2b0a2b9a0b296b083b3a2b0a2b9a0b296b083b9a2b3a2b0a292a0a940b2a670a492a390a3a253a351a051a64071a4a754a154b054a0549143904343514051))).map Grid.toRows)
private def box22706_13_gram64_run0 : Option (Grid 12) := box22706_13_gram64_run0Rows.map Grid.ofRows
private theorem box22706_13_gram64_run0_eq : (box22706_13_gram63_left.bind (run row22706Orientation.signs 32 0xb296b1a26172b07276b1b781b271b4a0b940b296b083b3a2b1a2b0a2617276b1b781b271b4a0b940b2966193b083b3a2b1a2b0a2b271b4a0b940b296b083b3a2b0a26352b4a0b9406540b296b083b3a2b0a2b781b9a0b4a0b296b083b3a2b1a2b0a2b9a0b296b083b3a2b0a2b9a0b296b083b3a2b0a2b9a0b296b083b3a2b0a2b9a0b296b083b9a2b3a2b0a292a0a940b2a670a492a390a3a253a351a051a64071a4a754a154b054a0549143904343514051)) = box22706_13_gram64_run0 := by decide +kernel

private def box22706_13_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram64_run0.bind (run row22706Orientation.signs 32 0xb296b1a26172b07276b1b781b271b4a0b940b296b083b3a2b1a2b0a2617276b1b781b271b4a0b940b2966193b083b3a2b1a2b0a2b271b4a0b940b296b083b3a2b0a26352b4a0b9406540b296b083b3a2b0a2b781b9a0b4a0b296b083b3a2b1a2b0a2b9a0b296b083b3a2b0a2b9a0b296b083))).map Grid.toRows)
private def box22706_13_gram64_run32 : Option (Grid 12) := box22706_13_gram64_run32Rows.map Grid.ofRows
private theorem box22706_13_gram64_run32_eq : (box22706_13_gram64_run0.bind (run row22706Orientation.signs 32 0xb296b1a26172b07276b1b781b271b4a0b940b296b083b3a2b1a2b0a2617276b1b781b271b4a0b940b2966193b083b3a2b1a2b0a2b271b4a0b940b296b083b3a2b0a26352b4a0b9406540b296b083b3a2b0a2b781b9a0b4a0b296b083b3a2b1a2b0a2b9a0b296b083b3a2b0a2b9a0b296b083)) = box22706_13_gram64_run32 := by decide +kernel

private def box22706_13_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram64_run32.bind (run row22706Orientation.signs 25 0xb296b1a26172b07276b1b781b271b4a0b940b296b083b3a2b1a2b0a2617276b1b781b271b4a0b940b2966193b083b3a2b1a2))).map Grid.toRows)
private def box22706_13_gram64_run64 : Option (Grid 12) := box22706_13_gram64_run64Rows.map Grid.ofRows
private theorem box22706_13_gram64_run64_eq : (box22706_13_gram64_run32.bind (run row22706Orientation.signs 25 0xb296b1a26172b07276b1b781b271b4a0b940b296b083b3a2b1a2b0a2617276b1b781b271b4a0b940b2966193b083b3a2b1a2)) = box22706_13_gram64_run64 := by decide +kernel

private theorem box22706_13_gram64_run : box22706_13_gram63_left.bind (run row22706Orientation.signs 89 0xb296b1a26172b07276b1b781b271b4a0b940b296b083b3a2b1a2b0a2617276b1b781b271b4a0b940b2966193b083b3a2b1a2b0a2b271b4a0b940b296b083b3a2b0a26352b4a0b9406540b296b083b3a2b0a2b781b9a0b4a0b296b083b3a2b1a2b0a2b9a0b296b083b3a2b0a2b9a0b296b083b3a2b0a2b9a0b296b083b3a2b0a2b9a0b296b083b9a2b3a2b0a292a0a940b2a670a492a390a3a253a351a051a64071a4a754a154b054a0549143904343514051) = box22706_13_gram64_run64 :=
  run_from_eq row22706Orientation.signs 32 57 0xb296b1a26172b07276b1b781b271b4a0b940b296b083b3a2b1a2b0a2617276b1b781b271b4a0b940b2966193b083b3a2b1a2b0a2b271b4a0b940b296b083b3a2b0a26352b4a0b9406540b296b083b3a2b0a2b781b9a0b4a0b296b083b3a2b1a2b0a2b9a0b296b083b3a2b0a2b9a0b296b083b3a2b0a2b9a0b296b083b3a2b0a2b9a0b296b083b9a2b3a2b0a292a0a940b2a670a492a390a3a253a351a051a64071a4a754a154b054a0549143904343514051 box22706_13_gram64_run0_eq (run_from_eq row22706Orientation.signs 32 25 0xb296b1a26172b07276b1b781b271b4a0b940b296b083b3a2b1a2b0a2617276b1b781b271b4a0b940b2966193b083b3a2b1a2b0a2b271b4a0b940b296b083b3a2b0a26352b4a0b9406540b296b083b3a2b0a2b781b9a0b4a0b296b083b3a2b1a2b0a2b9a0b296b083b3a2b0a2b9a0b296b083 box22706_13_gram64_run32_eq (box22706_13_gram64_run64_eq))

private def box22706_13_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram64_run64 0 0 0 5 (204939869034201) false).map Grid.toRows)
private def box22706_13_gram64_left : Option (Grid 12) := box22706_13_gram64_leftRows.map Grid.ofRows
private theorem box22706_13_gram64_left_eq : splitChild? row22706Orientation.signs box22706_13_gram64_run64 0 0 0 5 (204939869034201) false = box22706_13_gram64_left := by decide +kernel

private def box22706_13_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram64_run64 0 0 0 5 (204939869034201) true).map Grid.toRows)
private def box22706_13_gram64_right : Option (Grid 12) := box22706_13_gram64_rightRows.map Grid.ofRows
private theorem box22706_13_gram64_right_eq : splitChild? row22706Orientation.signs box22706_13_gram64_run64 0 0 0 5 (204939869034201) true = box22706_13_gram64_right := by decide +kernel

private def box22706_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram64_left.bind (run row22706Orientation.signs 32 0xb186b176619481b261b2b1a2b1826472b17286427642813286b176b182b1b781b27182716490425084303210b29671a4a754619391439043b1a2647261728072607263527532813276b182b1b781b2718271735143514051b7217321425032502150b9405310))).map Grid.toRows)
private def box22706_13_gram65_run0 : Option (Grid 12) := box22706_13_gram65_run0Rows.map Grid.ofRows
private theorem box22706_13_gram65_run0_eq : (box22706_13_gram64_left.bind (run row22706Orientation.signs 32 0xb186b176619481b261b2b1a2b1826472b17286427642813286b176b182b1b781b27182716490425084303210b29671a4a754619391439043b1a2647261728072607263527532813276b182b1b781b2718271735143514051b7217321425032502150b9405310)) = box22706_13_gram65_run0 := by decide +kernel

private def box22706_13_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram65_run0.bind (run row22706Orientation.signs 19 0xb186b176619481b261b2b1a2b1826472b17286427642813286b176b182b1b781b27182716490))).map Grid.toRows)
private def box22706_13_gram65_run32 : Option (Grid 12) := box22706_13_gram65_run32Rows.map Grid.ofRows
private theorem box22706_13_gram65_run32_eq : (box22706_13_gram65_run0.bind (run row22706Orientation.signs 19 0xb186b176619481b261b2b1a2b1826472b17286427642813286b176b182b1b781b27182716490)) = box22706_13_gram65_run32 := by decide +kernel

private theorem box22706_13_gram65_run : box22706_13_gram64_left.bind (run row22706Orientation.signs 51 0xb186b176619481b261b2b1a2b1826472b17286427642813286b176b182b1b781b27182716490425084303210b29671a4a754619391439043b1a2647261728072607263527532813276b182b1b781b2718271735143514051b7217321425032502150b9405310) = box22706_13_gram65_run32 :=
  run_from_eq row22706Orientation.signs 32 19 0xb186b176619481b261b2b1a2b1826472b17286427642813286b176b182b1b781b27182716490425084303210b29671a4a754619391439043b1a2647261728072607263527532813276b182b1b781b2718271735143514051b7217321425032502150b9405310 box22706_13_gram65_run0_eq (box22706_13_gram65_run32_eq)

def box22706_13_gram65 : Tree 12 := .close 51 0xb186b176619481b261b2b1a2b1826472b17286427642813286b176b182b1b781b27182716490425084303210b29671a4a754619391439043b1a2647261728072607263527532813276b182b1b781b2718271735143514051b7217321425032502150b9405310
private theorem box22706_13_gram65_checked : box22706_13_gram65.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram64_left = true :=
  Tree.checkToFrom_close_eq box22706_13_gram65_run (by decide +kernel)

private def box22706_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram64_right.bind (run row22706Orientation.signs 13 0x312032b8b29692a3a253b3a282b18271a35132502150b9405310))).map Grid.toRows)
private def box22706_13_gram66_run0 : Option (Grid 12) := box22706_13_gram66_run0Rows.map Grid.ofRows
private theorem box22706_13_gram66_run0_eq : (box22706_13_gram64_right.bind (run row22706Orientation.signs 13 0x312032b8b29692a3a253b3a282b18271a35132502150b9405310)) = box22706_13_gram66_run0 := by decide +kernel

private theorem box22706_13_gram66_run : box22706_13_gram64_right.bind (run row22706Orientation.signs 13 0x312032b8b29692a3a253b3a282b18271a35132502150b9405310) = box22706_13_gram66_run0 :=
  box22706_13_gram66_run0_eq

def box22706_13_gram66 : Tree 12 := .close 13 0x312032b8b29692a3a253b3a282b18271a35132502150b9405310
private theorem box22706_13_gram66_checked : box22706_13_gram66.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram64_right = true :=
  Tree.checkToFrom_close_eq box22706_13_gram66_run (by decide +kernel)

def box22706_13_gram64 : Tree 12 := .split 89 0xb296b1a26172b07276b1b781b271b4a0b940b296b083b3a2b1a2b0a2617276b1b781b271b4a0b940b2966193b083b3a2b1a2b0a2b271b4a0b940b296b083b3a2b0a26352b4a0b9406540b296b083b3a2b0a2b781b9a0b4a0b296b083b3a2b1a2b0a2b9a0b296b083b3a2b0a2b9a0b296b083b3a2b0a2b9a0b296b083b3a2b0a2b9a0b296b083b9a2b3a2b0a292a0a940b2a670a492a390a3a253a351a051a64071a4a754a154b054a0549143904343514051 0 5 (204939869034201) box22706_13_gram65 box22706_13_gram66
private theorem box22706_13_gram64_checked : box22706_13_gram64.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram63_left = true :=
  Tree.checkToFrom_split_eq box22706_13_gram64_run box22706_13_gram64_left_eq box22706_13_gram64_right_eq box22706_13_gram65_checked box22706_13_gram66_checked

private def box22706_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram63_right.bind (run row22706Orientation.signs 32 0xb187b29681b2b1a2b182b17282b1b781b271b721b940b296b083b3a2b1a2b172b072b781b271b4a0b940b296b083b3a2b1a2b072b781b4a0b940b296b083b3a2b1a2b072b781b4a0b940b296b283b083b3a2b1a2b0a2b4a0b940b296b283b083b3a2b0a2b9a0b4a0b296b283b083b3a2b0a2b9a0b296b083b3a2b0a2b9a0b296b083b3a2b0a2b9a0b296b083b3a2b0a2b9a092a0a940b2a690a3b083a253b3a2b0a28271a351a051a64071a470a4a754a154b054a0544051))).map Grid.toRows)
private def box22706_13_gram67_run0 : Option (Grid 12) := box22706_13_gram67_run0Rows.map Grid.ofRows
private theorem box22706_13_gram67_run0_eq : (box22706_13_gram63_right.bind (run row22706Orientation.signs 32 0xb187b29681b2b1a2b182b17282b1b781b271b721b940b296b083b3a2b1a2b172b072b781b271b4a0b940b296b083b3a2b1a2b072b781b4a0b940b296b083b3a2b1a2b072b781b4a0b940b296b283b083b3a2b1a2b0a2b4a0b940b296b283b083b3a2b0a2b9a0b4a0b296b283b083b3a2b0a2b9a0b296b083b3a2b0a2b9a0b296b083b3a2b0a2b9a0b296b083b3a2b0a2b9a092a0a940b2a690a3b083a253b3a2b0a28271a351a051a64071a470a4a754a154b054a0544051)) = box22706_13_gram67_run0 := by decide +kernel

private def box22706_13_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram67_run0.bind (run row22706Orientation.signs 32 0xb187b29681b2b1a2b182b17282b1b781b271b721b940b296b083b3a2b1a2b172b072b781b271b4a0b940b296b083b3a2b1a2b072b781b4a0b940b296b083b3a2b1a2b072b781b4a0b940b296b283b083b3a2b1a2b0a2b4a0b940b296b283b083b3a2b0a2b9a0b4a0b296b283b083b3a2b0a2b9a0b296b083))).map Grid.toRows)
private def box22706_13_gram67_run32 : Option (Grid 12) := box22706_13_gram67_run32Rows.map Grid.ofRows
private theorem box22706_13_gram67_run32_eq : (box22706_13_gram67_run0.bind (run row22706Orientation.signs 32 0xb187b29681b2b1a2b182b17282b1b781b271b721b940b296b083b3a2b1a2b172b072b781b271b4a0b940b296b083b3a2b1a2b072b781b4a0b940b296b083b3a2b1a2b072b781b4a0b940b296b283b083b3a2b1a2b0a2b4a0b940b296b283b083b3a2b0a2b9a0b4a0b296b283b083b3a2b0a2b9a0b296b083)) = box22706_13_gram67_run32 := by decide +kernel

private def box22706_13_gram67_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram67_run32.bind (run row22706Orientation.signs 28 0xb187b29681b2b1a2b182b17282b1b781b271b721b940b296b083b3a2b1a2b172b072b781b271b4a0b940b296b083b3a2b1a2b072b781b4a0))).map Grid.toRows)
private def box22706_13_gram67_run64 : Option (Grid 12) := box22706_13_gram67_run64Rows.map Grid.ofRows
private theorem box22706_13_gram67_run64_eq : (box22706_13_gram67_run32.bind (run row22706Orientation.signs 28 0xb187b29681b2b1a2b182b17282b1b781b271b721b940b296b083b3a2b1a2b172b072b781b271b4a0b940b296b083b3a2b1a2b072b781b4a0)) = box22706_13_gram67_run64 := by decide +kernel

private theorem box22706_13_gram67_run : box22706_13_gram63_right.bind (run row22706Orientation.signs 92 0xb187b29681b2b1a2b182b17282b1b781b271b721b940b296b083b3a2b1a2b172b072b781b271b4a0b940b296b083b3a2b1a2b072b781b4a0b940b296b083b3a2b1a2b072b781b4a0b940b296b283b083b3a2b1a2b0a2b4a0b940b296b283b083b3a2b0a2b9a0b4a0b296b283b083b3a2b0a2b9a0b296b083b3a2b0a2b9a0b296b083b3a2b0a2b9a0b296b083b3a2b0a2b9a092a0a940b2a690a3b083a253b3a2b0a28271a351a051a64071a470a4a754a154b054a0544051) = box22706_13_gram67_run64 :=
  run_from_eq row22706Orientation.signs 32 60 0xb187b29681b2b1a2b182b17282b1b781b271b721b940b296b083b3a2b1a2b172b072b781b271b4a0b940b296b083b3a2b1a2b072b781b4a0b940b296b083b3a2b1a2b072b781b4a0b940b296b283b083b3a2b1a2b0a2b4a0b940b296b283b083b3a2b0a2b9a0b4a0b296b283b083b3a2b0a2b9a0b296b083b3a2b0a2b9a0b296b083b3a2b0a2b9a0b296b083b3a2b0a2b9a092a0a940b2a690a3b083a253b3a2b0a28271a351a051a64071a470a4a754a154b054a0544051 box22706_13_gram67_run0_eq (run_from_eq row22706Orientation.signs 32 28 0xb187b29681b2b1a2b182b17282b1b781b271b721b940b296b083b3a2b1a2b172b072b781b271b4a0b940b296b083b3a2b1a2b072b781b4a0b940b296b083b3a2b1a2b072b781b4a0b940b296b283b083b3a2b1a2b0a2b4a0b940b296b283b083b3a2b0a2b9a0b4a0b296b283b083b3a2b0a2b9a0b296b083 box22706_13_gram67_run32_eq (box22706_13_gram67_run64_eq))

private def box22706_13_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram67_run64 0 0 0 5 (204939869034201) false).map Grid.toRows)
private def box22706_13_gram67_left : Option (Grid 12) := box22706_13_gram67_leftRows.map Grid.ofRows
private theorem box22706_13_gram67_left_eq : splitChild? row22706Orientation.signs box22706_13_gram67_run64 0 0 0 5 (204939869034201) false = box22706_13_gram67_left := by decide +kernel

private def box22706_13_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram67_run64 0 0 0 5 (204939869034201) true).map Grid.toRows)
private def box22706_13_gram67_right : Option (Grid 12) := box22706_13_gram67_rightRows.map Grid.ofRows
private theorem box22706_13_gram67_right_eq : splitChild? row22706Orientation.signs box22706_13_gram67_run64 0 0 0 5 (204939869034201) true = box22706_13_gram67_right := by decide +kernel

private def box22706_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram67_left.bind (run row22706Orientation.signs 3 0xb781b7212150))).map Grid.toRows)
private def box22706_13_gram68_run0 : Option (Grid 12) := box22706_13_gram68_run0Rows.map Grid.ofRows
private theorem box22706_13_gram68_run0_eq : (box22706_13_gram67_left.bind (run row22706Orientation.signs 3 0xb781b7212150)) = box22706_13_gram68_run0 := by decide +kernel

private theorem box22706_13_gram68_run : box22706_13_gram67_left.bind (run row22706Orientation.signs 3 0xb781b7212150) = box22706_13_gram68_run0 :=
  box22706_13_gram68_run0_eq

def box22706_13_gram68 : Tree 12 := .close 3 0xb781b7212150
private theorem box22706_13_gram68_checked : box22706_13_gram68.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram67_left = true :=
  Tree.checkToFrom_close_eq box22706_13_gram68_run (by decide +kernel)

private def box22706_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram67_right.bind (run row22706Orientation.signs 3 0xb781b7212150))).map Grid.toRows)
private def box22706_13_gram69_run0 : Option (Grid 12) := box22706_13_gram69_run0Rows.map Grid.ofRows
private theorem box22706_13_gram69_run0_eq : (box22706_13_gram67_right.bind (run row22706Orientation.signs 3 0xb781b7212150)) = box22706_13_gram69_run0 := by decide +kernel

private theorem box22706_13_gram69_run : box22706_13_gram67_right.bind (run row22706Orientation.signs 3 0xb781b7212150) = box22706_13_gram69_run0 :=
  box22706_13_gram69_run0_eq

def box22706_13_gram69 : Tree 12 := .close 3 0xb781b7212150
private theorem box22706_13_gram69_checked : box22706_13_gram69.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram67_right = true :=
  Tree.checkToFrom_close_eq box22706_13_gram69_run (by decide +kernel)

def box22706_13_gram67 : Tree 12 := .split 92 0xb187b29681b2b1a2b182b17282b1b781b271b721b940b296b083b3a2b1a2b172b072b781b271b4a0b940b296b083b3a2b1a2b072b781b4a0b940b296b083b3a2b1a2b072b781b4a0b940b296b283b083b3a2b1a2b0a2b4a0b940b296b283b083b3a2b0a2b9a0b4a0b296b283b083b3a2b0a2b9a0b296b083b3a2b0a2b9a0b296b083b3a2b0a2b9a0b296b083b3a2b0a2b9a092a0a940b2a690a3b083a253b3a2b0a28271a351a051a64071a470a4a754a154b054a0544051 0 5 (204939869034201) box22706_13_gram68 box22706_13_gram69
private theorem box22706_13_gram67_checked : box22706_13_gram67.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram63_right = true :=
  Tree.checkToFrom_split_eq box22706_13_gram67_run box22706_13_gram67_left_eq box22706_13_gram67_right_eq box22706_13_gram68_checked box22706_13_gram69_checked

def box22706_13_gram63 : Tree 12 := .split 27 0xb4a03210b583b083b3a2b2a6b4a5b5832153b3a28532753285718271a6403210b2a671a4a754a054a2537532a3514051325021505310 4 5 (108042922162158) box22706_13_gram64 box22706_13_gram67
private theorem box22706_13_gram63_checked : box22706_13_gram63.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram59_right = true :=
  Tree.checkToFrom_split_eq box22706_13_gram63_run box22706_13_gram63_left_eq box22706_13_gram63_right_eq box22706_13_gram64_checked box22706_13_gram67_checked

def box22706_13_gram59 : Tree 12 := .split 6 0x8073a64070a4a051a754a154 0 5 (200919752232830) box22706_13_gram60 box22706_13_gram63
theorem box22706_13_gram59_checked : box22706_13_gram59.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram47_right = true :=
  Tree.checkToFrom_split_eq box22706_13_gram59_run box22706_13_gram59_left_eq box22706_13_gram59_right_eq box22706_13_gram60_checked box22706_13_gram63_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
