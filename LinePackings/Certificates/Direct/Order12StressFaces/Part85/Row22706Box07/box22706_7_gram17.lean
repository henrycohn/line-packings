module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box07.Bounds

/-! # Gram checks for row 22706 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22706_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram5_right.bind (run row22706Orientation.signs 3 0x6490a1544051))).map Grid.toRows)
private def box22706_7_gram17_run0 : Option (Grid 12) := box22706_7_gram17_run0Rows.map Grid.ofRows
private theorem box22706_7_gram17_run0_eq : (box22706_7_gram5_right.bind (run row22706Orientation.signs 3 0x6490a1544051)) = box22706_7_gram17_run0 := by decide +kernel

private theorem box22706_7_gram17_run : box22706_7_gram5_right.bind (run row22706Orientation.signs 3 0x6490a1544051) = box22706_7_gram17_run0 :=
  box22706_7_gram17_run0_eq

private def box22706_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_7_gram17_run0 0 0 0 5 (185342517858401) false).map Grid.toRows)
private def box22706_7_gram17_left : Option (Grid 12) := box22706_7_gram17_leftRows.map Grid.ofRows
private theorem box22706_7_gram17_left_eq : splitChild? row22706Orientation.signs box22706_7_gram17_run0 0 0 0 5 (185342517858401) false = box22706_7_gram17_left := by decide +kernel

private def box22706_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_7_gram17_run0 0 0 0 5 (185342517858401) true).map Grid.toRows)
private def box22706_7_gram17_right : Option (Grid 12) := box22706_7_gram17_rightRows.map Grid.ofRows
private theorem box22706_7_gram17_right_eq : splitChild? row22706Orientation.signs box22706_7_gram17_run0 0 0 0 5 (185342517858401) true = box22706_7_gram17_right := by decide +kernel

private def box22706_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram17_left.bind (run row22706Orientation.signs 32 0x70b880b4b7a470a4b064b781b4a06490b46090b8a0b6b1a4b064a754b0839863b3a26052753286b1b761b9a0b4a0b960b460a940a640b13086baa0b661a580b4b1a4b264b064b083b3a2a6b0b4a0b460b264b064b083a253b3a2a321b4a06490b4606540843021303210b2a6b083a253b3a2b06263526052a32121303210b2a6a253a640654021303210a751a34142a06490425021303210715460527532a85173514351a0518051405185313250215065405310))).map Grid.toRows)
private def box22706_7_gram18_run0 : Option (Grid 12) := box22706_7_gram18_run0Rows.map Grid.ofRows
private theorem box22706_7_gram18_run0_eq : (box22706_7_gram17_left.bind (run row22706Orientation.signs 32 0x70b880b4b7a470a4b064b781b4a06490b46090b8a0b6b1a4b064a754b0839863b3a26052753286b1b761b9a0b4a0b960b460a940a640b13086baa0b661a580b4b1a4b264b064b083b3a2a6b0b4a0b460b264b064b083a253b3a2a321b4a06490b4606540843021303210b2a6b083a253b3a2b06263526052a32121303210b2a6a253a640654021303210a751a34142a06490425021303210715460527532a85173514351a0518051405185313250215065405310)) = box22706_7_gram18_run0 := by decide +kernel

private def box22706_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram18_run0.bind (run row22706Orientation.signs 32 0x70b880b4b7a470a4b064b781b4a06490b46090b8a0b6b1a4b064a754b0839863b3a26052753286b1b761b9a0b4a0b960b460a940a640b13086baa0b661a580b4b1a4b264b064b083b3a2a6b0b4a0b460b264b064b083a253b3a2a321b4a06490b4606540843021303210b2a6b083a253b3a2b062))).map Grid.toRows)
private def box22706_7_gram18_run32 : Option (Grid 12) := box22706_7_gram18_run32Rows.map Grid.ofRows
private theorem box22706_7_gram18_run32_eq : (box22706_7_gram18_run0.bind (run row22706Orientation.signs 32 0x70b880b4b7a470a4b064b781b4a06490b46090b8a0b6b1a4b064a754b0839863b3a26052753286b1b761b9a0b4a0b960b460a940a640b13086baa0b661a580b4b1a4b264b064b083b3a2a6b0b4a0b460b264b064b083a253b3a2a321b4a06490b4606540843021303210b2a6b083a253b3a2b062)) = box22706_7_gram18_run32 := by decide +kernel

private def box22706_7_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram18_run32.bind (run row22706Orientation.signs 26 0x70b880b4b7a470a4b064b781b4a06490b46090b8a0b6b1a4b064a754b0839863b3a26052753286b1b761b9a0b4a0b960b460a940))).map Grid.toRows)
private def box22706_7_gram18_run64 : Option (Grid 12) := box22706_7_gram18_run64Rows.map Grid.ofRows
private theorem box22706_7_gram18_run64_eq : (box22706_7_gram18_run32.bind (run row22706Orientation.signs 26 0x70b880b4b7a470a4b064b781b4a06490b46090b8a0b6b1a4b064a754b0839863b3a26052753286b1b761b9a0b4a0b960b460a940)) = box22706_7_gram18_run64 := by decide +kernel

private theorem box22706_7_gram18_run : box22706_7_gram17_left.bind (run row22706Orientation.signs 90 0x70b880b4b7a470a4b064b781b4a06490b46090b8a0b6b1a4b064a754b0839863b3a26052753286b1b761b9a0b4a0b960b460a940a640b13086baa0b661a580b4b1a4b264b064b083b3a2a6b0b4a0b460b264b064b083a253b3a2a321b4a06490b4606540843021303210b2a6b083a253b3a2b06263526052a32121303210b2a6a253a640654021303210a751a34142a06490425021303210715460527532a85173514351a0518051405185313250215065405310) = box22706_7_gram18_run64 :=
  run_from_eq row22706Orientation.signs 32 58 0x70b880b4b7a470a4b064b781b4a06490b46090b8a0b6b1a4b064a754b0839863b3a26052753286b1b761b9a0b4a0b960b460a940a640b13086baa0b661a580b4b1a4b264b064b083b3a2a6b0b4a0b460b264b064b083a253b3a2a321b4a06490b4606540843021303210b2a6b083a253b3a2b06263526052a32121303210b2a6a253a640654021303210a751a34142a06490425021303210715460527532a85173514351a0518051405185313250215065405310 box22706_7_gram18_run0_eq (run_from_eq row22706Orientation.signs 32 26 0x70b880b4b7a470a4b064b781b4a06490b46090b8a0b6b1a4b064a754b0839863b3a26052753286b1b761b9a0b4a0b960b460a940a640b13086baa0b661a580b4b1a4b264b064b083b3a2a6b0b4a0b460b264b064b083a253b3a2a321b4a06490b4606540843021303210b2a6b083a253b3a2b062 box22706_7_gram18_run32_eq (box22706_7_gram18_run64_eq))

def box22706_7_gram18 : Tree 12 := .close 90 0x70b880b4b7a470a4b064b781b4a06490b46090b8a0b6b1a4b064a754b0839863b3a26052753286b1b761b9a0b4a0b960b460a940a640b13086baa0b661a580b4b1a4b264b064b083b3a2a6b0b4a0b460b264b064b083a253b3a2a321b4a06490b4606540843021303210b2a6b083a253b3a2b06263526052a32121303210b2a6a253a640654021303210a751a34142a06490425021303210715460527532a85173514351a0518051405185313250215065405310
private theorem box22706_7_gram18_checked : box22706_7_gram18.checkToFrom row22706Orientation.signs (fun _ => false) box22706_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box22706_7_gram18_run (by decide +kernel)

private def box22706_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram17_right.bind (run row22706Orientation.signs 8 0x75323210215332102153a05121505310))).map Grid.toRows)
private def box22706_7_gram19_run0 : Option (Grid 12) := box22706_7_gram19_run0Rows.map Grid.ofRows
private theorem box22706_7_gram19_run0_eq : (box22706_7_gram17_right.bind (run row22706Orientation.signs 8 0x75323210215332102153a05121505310)) = box22706_7_gram19_run0 := by decide +kernel

private theorem box22706_7_gram19_run : box22706_7_gram17_right.bind (run row22706Orientation.signs 8 0x75323210215332102153a05121505310) = box22706_7_gram19_run0 :=
  box22706_7_gram19_run0_eq

private def box22706_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_7_gram19_run0 0 0 4 5 (104814345689621) false).map Grid.toRows)
private def box22706_7_gram19_left : Option (Grid 12) := box22706_7_gram19_leftRows.map Grid.ofRows
private theorem box22706_7_gram19_left_eq : splitChild? row22706Orientation.signs box22706_7_gram19_run0 0 0 4 5 (104814345689621) false = box22706_7_gram19_left := by decide +kernel

private def box22706_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_7_gram19_run0 0 0 4 5 (104814345689621) true).map Grid.toRows)
private def box22706_7_gram19_right : Option (Grid 12) := box22706_7_gram19_rightRows.map Grid.ofRows
private theorem box22706_7_gram19_right_eq : splitChild? row22706Orientation.signs box22706_7_gram19_run0 0 0 4 5 (104814345689621) true = box22706_7_gram19_right := by decide +kernel

private def box22706_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram19_left.bind (run row22706Orientation.signs 25 0xb4a0b083b3a2b062b2a6b4a5b5838073b5a2b3a285718271a640b2a671a470a4a754a253a751a051a341a640a15443514051))).map Grid.toRows)
private def box22706_7_gram20_run0 : Option (Grid 12) := box22706_7_gram20_run0Rows.map Grid.ofRows
private theorem box22706_7_gram20_run0_eq : (box22706_7_gram19_left.bind (run row22706Orientation.signs 25 0xb4a0b083b3a2b062b2a6b4a5b5838073b5a2b3a285718271a640b2a671a470a4a754a253a751a051a341a640a15443514051)) = box22706_7_gram20_run0 := by decide +kernel

private theorem box22706_7_gram20_run : box22706_7_gram19_left.bind (run row22706Orientation.signs 25 0xb4a0b083b3a2b062b2a6b4a5b5838073b5a2b3a285718271a640b2a671a470a4a754a253a751a051a341a640a15443514051) = box22706_7_gram20_run0 :=
  box22706_7_gram20_run0_eq

private def box22706_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_7_gram20_run0 0 0 0 5 (196042944126188) false).map Grid.toRows)
private def box22706_7_gram20_left : Option (Grid 12) := box22706_7_gram20_leftRows.map Grid.ofRows
private theorem box22706_7_gram20_left_eq : splitChild? row22706Orientation.signs box22706_7_gram20_run0 0 0 0 5 (196042944126188) false = box22706_7_gram20_left := by decide +kernel

private def box22706_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_7_gram20_run0 0 0 0 5 (196042944126188) true).map Grid.toRows)
private def box22706_7_gram20_right : Option (Grid 12) := box22706_7_gram20_rightRows.map Grid.ofRows
private theorem box22706_7_gram20_right_eq : splitChild? row22706Orientation.signs box22706_7_gram20_run0 0 0 0 5 (196042944126188) true = box22706_7_gram20_right := by decide +kernel

private def box22706_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram20_left.bind (run row22706Orientation.signs 32 0xb1a2b182b132813282ba32b8b396b296b1a5b283b3a26352a832b9a092a0a9403210b0a6b064b054b583b083a253b3a260528271a351a05180213250215065405310))).map Grid.toRows)
private def box22706_7_gram21_run0 : Option (Grid 12) := box22706_7_gram21_run0Rows.map Grid.ofRows
private theorem box22706_7_gram21_run0_eq : (box22706_7_gram20_left.bind (run row22706Orientation.signs 32 0xb1a2b182b132813282ba32b8b396b296b1a5b283b3a26352a832b9a092a0a9403210b0a6b064b054b583b083a253b3a260528271a351a05180213250215065405310)) = box22706_7_gram21_run0 := by decide +kernel

private def box22706_7_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram21_run0.bind (run row22706Orientation.signs 1 0xb1a2))).map Grid.toRows)
private def box22706_7_gram21_run32 : Option (Grid 12) := box22706_7_gram21_run32Rows.map Grid.ofRows
private theorem box22706_7_gram21_run32_eq : (box22706_7_gram21_run0.bind (run row22706Orientation.signs 1 0xb1a2)) = box22706_7_gram21_run32 := by decide +kernel

private theorem box22706_7_gram21_run : box22706_7_gram20_left.bind (run row22706Orientation.signs 33 0xb1a2b182b132813282ba32b8b396b296b1a5b283b3a26352a832b9a092a0a9403210b0a6b064b054b583b083a253b3a260528271a351a05180213250215065405310) = box22706_7_gram21_run32 :=
  run_from_eq row22706Orientation.signs 32 1 0xb1a2b182b132813282ba32b8b396b296b1a5b283b3a26352a832b9a092a0a9403210b0a6b064b054b583b083a253b3a260528271a351a05180213250215065405310 box22706_7_gram21_run0_eq (box22706_7_gram21_run32_eq)

def box22706_7_gram21 : Tree 12 := .close 33 0xb1a2b182b132813282ba32b8b396b296b1a5b283b3a26352a832b9a092a0a9403210b0a6b064b054b583b083a253b3a260528271a351a05180213250215065405310
private theorem box22706_7_gram21_checked : box22706_7_gram21.checkToFrom row22706Orientation.signs (fun _ => false) box22706_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box22706_7_gram21_run (by decide +kernel)

private def box22706_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram20_right.bind (run row22706Orientation.signs 32 0xb18781b2b182b172b781b72182bab296b1a2a832b9a0b296b1a5b064b283b0832153b3a28021b9a0b4a092a0a9403210b2a6b054a054b583b083a2532153b043b3a285328271a35140518021325021505310))).map Grid.toRows)
private def box22706_7_gram22_run0 : Option (Grid 12) := box22706_7_gram22_run0Rows.map Grid.ofRows
private theorem box22706_7_gram22_run0_eq : (box22706_7_gram20_right.bind (run row22706Orientation.signs 32 0xb18781b2b182b172b781b72182bab296b1a2a832b9a0b296b1a5b064b283b0832153b3a28021b9a0b4a092a0a9403210b2a6b054a054b583b083a2532153b043b3a285328271a35140518021325021505310)) = box22706_7_gram22_run0 := by decide +kernel

private def box22706_7_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram22_run0.bind (run row22706Orientation.signs 9 0xb18781b2b182b172b781b72182bab296b1a2))).map Grid.toRows)
private def box22706_7_gram22_run32 : Option (Grid 12) := box22706_7_gram22_run32Rows.map Grid.ofRows
private theorem box22706_7_gram22_run32_eq : (box22706_7_gram22_run0.bind (run row22706Orientation.signs 9 0xb18781b2b182b172b781b72182bab296b1a2)) = box22706_7_gram22_run32 := by decide +kernel

private theorem box22706_7_gram22_run : box22706_7_gram20_right.bind (run row22706Orientation.signs 41 0xb18781b2b182b172b781b72182bab296b1a2a832b9a0b296b1a5b064b283b0832153b3a28021b9a0b4a092a0a9403210b2a6b054a054b583b083a2532153b043b3a285328271a35140518021325021505310) = box22706_7_gram22_run32 :=
  run_from_eq row22706Orientation.signs 32 9 0xb18781b2b182b172b781b72182bab296b1a2a832b9a0b296b1a5b064b283b0832153b3a28021b9a0b4a092a0a9403210b2a6b054a054b583b083a2532153b043b3a285328271a35140518021325021505310 box22706_7_gram22_run0_eq (box22706_7_gram22_run32_eq)

def box22706_7_gram22 : Tree 12 := .close 41 0xb18781b2b182b172b781b72182bab296b1a2a832b9a0b296b1a5b064b283b0832153b3a28021b9a0b4a092a0a9403210b2a6b054a054b583b083a2532153b043b3a285328271a35140518021325021505310
private theorem box22706_7_gram22_checked : box22706_7_gram22.checkToFrom row22706Orientation.signs (fun _ => false) box22706_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box22706_7_gram22_run (by decide +kernel)

def box22706_7_gram20 : Tree 12 := .split 25 0xb4a0b083b3a2b062b2a6b4a5b5838073b5a2b3a285718271a640b2a671a470a4a754a253a751a051a341a640a15443514051 0 5 (196042944126188) box22706_7_gram21 box22706_7_gram22
private theorem box22706_7_gram20_checked : box22706_7_gram20.checkToFrom row22706Orientation.signs (fun _ => false) box22706_7_gram19_left = true :=
  Tree.checkToFrom_split_eq box22706_7_gram20_run box22706_7_gram20_left_eq box22706_7_gram20_right_eq box22706_7_gram21_checked box22706_7_gram22_checked

private def box22706_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram19_right.bind (run row22706Orientation.signs 25 0xb4a0b083b3a2b062b2a6b4a5b5838073b3a28571a640b2a671a470a4a754a253a751a351a051a341a640a154a05443514051))).map Grid.toRows)
private def box22706_7_gram23_run0 : Option (Grid 12) := box22706_7_gram23_run0Rows.map Grid.ofRows
private theorem box22706_7_gram23_run0_eq : (box22706_7_gram19_right.bind (run row22706Orientation.signs 25 0xb4a0b083b3a2b062b2a6b4a5b5838073b3a28571a640b2a671a470a4a754a253a751a351a051a341a640a154a05443514051)) = box22706_7_gram23_run0 := by decide +kernel

private theorem box22706_7_gram23_run : box22706_7_gram19_right.bind (run row22706Orientation.signs 25 0xb4a0b083b3a2b062b2a6b4a5b5838073b3a28571a640b2a671a470a4a754a253a751a351a051a341a640a154a05443514051) = box22706_7_gram23_run0 :=
  box22706_7_gram23_run0_eq

private def box22706_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_7_gram23_run0 0 0 0 5 (196042944126188) false).map Grid.toRows)
private def box22706_7_gram23_left : Option (Grid 12) := box22706_7_gram23_leftRows.map Grid.ofRows
private theorem box22706_7_gram23_left_eq : splitChild? row22706Orientation.signs box22706_7_gram23_run0 0 0 0 5 (196042944126188) false = box22706_7_gram23_left := by decide +kernel

private def box22706_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_7_gram23_run0 0 0 0 5 (196042944126188) true).map Grid.toRows)
private def box22706_7_gram23_right : Option (Grid 12) := box22706_7_gram23_rightRows.map Grid.ofRows
private theorem box22706_7_gram23_right_eq : splitChild? row22706Orientation.signs box22706_7_gram23_run0 0 0 0 5 (196042944126188) true = box22706_7_gram23_right := by decide +kernel

private def box22706_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram23_left.bind (run row22706Orientation.signs 21 0x32b8b396b29663528271b9a092a0a940321071a4b064a754b054b58375327351a0514051215065405310))).map Grid.toRows)
private def box22706_7_gram24_run0 : Option (Grid 12) := box22706_7_gram24_run0Rows.map Grid.ofRows
private theorem box22706_7_gram24_run0_eq : (box22706_7_gram23_left.bind (run row22706Orientation.signs 21 0x32b8b396b29663528271b9a092a0a940321071a4b064a754b054b58375327351a0514051215065405310)) = box22706_7_gram24_run0 := by decide +kernel

private theorem box22706_7_gram24_run : box22706_7_gram23_left.bind (run row22706Orientation.signs 21 0x32b8b396b29663528271b9a092a0a940321071a4b064a754b054b58375327351a0514051215065405310) = box22706_7_gram24_run0 :=
  box22706_7_gram24_run0_eq

def box22706_7_gram24 : Tree 12 := .close 21 0x32b8b396b29663528271b9a092a0a940321071a4b064a754b054b58375327351a0514051215065405310
private theorem box22706_7_gram24_checked : box22706_7_gram24.checkToFrom row22706Orientation.signs (fun _ => false) box22706_7_gram23_left = true :=
  Tree.checkToFrom_close_eq box22706_7_gram24_run (by decide +kernel)

private def box22706_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram23_right.bind (run row22706Orientation.signs 32 0x83b2b3828271b340321082baa2b8a2b6b29671a4b064a754b2832153b3a2a83275328271b9a0b4a092a0a9403210b2a671a4b064a754b054b0838073a2532153b043b3a27532a3514351a05140517321325021505310))).map Grid.toRows)
private def box22706_7_gram25_run0 : Option (Grid 12) := box22706_7_gram25_run0Rows.map Grid.ofRows
private theorem box22706_7_gram25_run0_eq : (box22706_7_gram23_right.bind (run row22706Orientation.signs 32 0x83b2b3828271b340321082baa2b8a2b6b29671a4b064a754b2832153b3a2a83275328271b9a0b4a092a0a9403210b2a671a4b064a754b054b0838073a2532153b043b3a27532a3514351a05140517321325021505310)) = box22706_7_gram25_run0 := by decide +kernel

private def box22706_7_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram25_run0.bind (run row22706Orientation.signs 11 0x83b2b3828271b340321082baa2b8a2b6b29671a4b064))).map Grid.toRows)
private def box22706_7_gram25_run32 : Option (Grid 12) := box22706_7_gram25_run32Rows.map Grid.ofRows
private theorem box22706_7_gram25_run32_eq : (box22706_7_gram25_run0.bind (run row22706Orientation.signs 11 0x83b2b3828271b340321082baa2b8a2b6b29671a4b064)) = box22706_7_gram25_run32 := by decide +kernel

private theorem box22706_7_gram25_run : box22706_7_gram23_right.bind (run row22706Orientation.signs 43 0x83b2b3828271b340321082baa2b8a2b6b29671a4b064a754b2832153b3a2a83275328271b9a0b4a092a0a9403210b2a671a4b064a754b054b0838073a2532153b043b3a27532a3514351a05140517321325021505310) = box22706_7_gram25_run32 :=
  run_from_eq row22706Orientation.signs 32 11 0x83b2b3828271b340321082baa2b8a2b6b29671a4b064a754b2832153b3a2a83275328271b9a0b4a092a0a9403210b2a671a4b064a754b054b0838073a2532153b043b3a27532a3514351a05140517321325021505310 box22706_7_gram25_run0_eq (box22706_7_gram25_run32_eq)

def box22706_7_gram25 : Tree 12 := .close 43 0x83b2b3828271b340321082baa2b8a2b6b29671a4b064a754b2832153b3a2a83275328271b9a0b4a092a0a9403210b2a671a4b064a754b054b0838073a2532153b043b3a27532a3514351a05140517321325021505310
private theorem box22706_7_gram25_checked : box22706_7_gram25.checkToFrom row22706Orientation.signs (fun _ => false) box22706_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box22706_7_gram25_run (by decide +kernel)

def box22706_7_gram23 : Tree 12 := .split 25 0xb4a0b083b3a2b062b2a6b4a5b5838073b3a28571a640b2a671a470a4a754a253a751a351a051a341a640a154a05443514051 0 5 (196042944126188) box22706_7_gram24 box22706_7_gram25
private theorem box22706_7_gram23_checked : box22706_7_gram23.checkToFrom row22706Orientation.signs (fun _ => false) box22706_7_gram19_right = true :=
  Tree.checkToFrom_split_eq box22706_7_gram23_run box22706_7_gram23_left_eq box22706_7_gram23_right_eq box22706_7_gram24_checked box22706_7_gram25_checked

def box22706_7_gram19 : Tree 12 := .split 8 0x75323210215332102153a05121505310 4 5 (104814345689621) box22706_7_gram20 box22706_7_gram23
private theorem box22706_7_gram19_checked : box22706_7_gram19.checkToFrom row22706Orientation.signs (fun _ => false) box22706_7_gram17_right = true :=
  Tree.checkToFrom_split_eq box22706_7_gram19_run box22706_7_gram19_left_eq box22706_7_gram19_right_eq box22706_7_gram20_checked box22706_7_gram23_checked

def box22706_7_gram17 : Tree 12 := .split 3 0x6490a1544051 0 5 (185342517858401) box22706_7_gram18 box22706_7_gram19
theorem box22706_7_gram17_checked : box22706_7_gram17.checkToFrom row22706Orientation.signs (fun _ => false) box22706_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box22706_7_gram17_run box22706_7_gram17_left_eq box22706_7_gram17_right_eq box22706_7_gram18_checked box22706_7_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
