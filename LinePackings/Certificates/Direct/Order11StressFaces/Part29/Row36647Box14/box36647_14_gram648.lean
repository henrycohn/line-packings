module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

/-! # Gram checks for row 36647 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_14_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram647_left.bind (run row36647Orientation.signs 4 0x615242a621a5a265))).map Grid.toRows)
private def box36647_14_gram648_run0 : Option (Grid 11) := box36647_14_gram648_run0Rows.map Grid.ofRows
private theorem box36647_14_gram648_run0_eq : (box36647_14_gram647_left.bind (run row36647Orientation.signs 4 0x615242a621a5a265)) = box36647_14_gram648_run0 := by decide +kernel

private theorem box36647_14_gram648_run : box36647_14_gram647_left.bind (run row36647Orientation.signs 4 0x615242a621a5a265) = box36647_14_gram648_run0 :=
  box36647_14_gram648_run0_eq

private def box36647_14_gram648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram648_run0 0 0 4 5 (28069434922940) false).map Grid.toRows)
private def box36647_14_gram648_left : Option (Grid 11) := box36647_14_gram648_leftRows.map Grid.ofRows
private theorem box36647_14_gram648_left_eq : splitChild? row36647Orientation.signs box36647_14_gram648_run0 0 0 4 5 (28069434922940) false = box36647_14_gram648_left := by decide +kernel

private def box36647_14_gram648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram648_run0 0 0 4 5 (28069434922940) true).map Grid.toRows)
private def box36647_14_gram648_right : Option (Grid 11) := box36647_14_gram648_rightRows.map Grid.ofRows
private theorem box36647_14_gram648_right_eq : splitChild? row36647Orientation.signs box36647_14_gram648_run0 0 0 4 5 (28069434922940) true = box36647_14_gram648_right := by decide +kernel

private def box36647_14_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram648_left.bind (run row36647Orientation.signs 3 0x215442659154))).map Grid.toRows)
private def box36647_14_gram649_run0 : Option (Grid 11) := box36647_14_gram649_run0Rows.map Grid.ofRows
private theorem box36647_14_gram649_run0_eq : (box36647_14_gram648_left.bind (run row36647Orientation.signs 3 0x215442659154)) = box36647_14_gram649_run0 := by decide +kernel

private theorem box36647_14_gram649_run : box36647_14_gram648_left.bind (run row36647Orientation.signs 3 0x215442659154) = box36647_14_gram649_run0 :=
  box36647_14_gram649_run0_eq

private def box36647_14_gram649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram649_run0 0 0 4 6 (-126695877778564) false).map Grid.toRows)
private def box36647_14_gram649_left : Option (Grid 11) := box36647_14_gram649_leftRows.map Grid.ofRows
private theorem box36647_14_gram649_left_eq : splitChild? row36647Orientation.signs box36647_14_gram649_run0 0 0 4 6 (-126695877778564) false = box36647_14_gram649_left := by decide +kernel

private def box36647_14_gram649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram649_run0 0 0 4 6 (-126695877778564) true).map Grid.toRows)
private def box36647_14_gram649_right : Option (Grid 11) := box36647_14_gram649_rightRows.map Grid.ofRows
private theorem box36647_14_gram649_right_eq : splitChild? row36647Orientation.signs box36647_14_gram649_run0 0 0 4 6 (-126695877778564) true = box36647_14_gram649_right := by decide +kernel

private def box36647_14_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram649_left.bind (run row36647Orientation.signs 8 0x61949164615221a66194915461529564))).map Grid.toRows)
private def box36647_14_gram650_run0 : Option (Grid 11) := box36647_14_gram650_run0Rows.map Grid.ofRows
private theorem box36647_14_gram650_run0_eq : (box36647_14_gram649_left.bind (run row36647Orientation.signs 8 0x61949164615221a66194915461529564)) = box36647_14_gram650_run0 := by decide +kernel

private theorem box36647_14_gram650_run : box36647_14_gram649_left.bind (run row36647Orientation.signs 8 0x61949164615221a66194915461529564) = box36647_14_gram650_run0 :=
  box36647_14_gram650_run0_eq

private def box36647_14_gram650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram650_run0 0 0 5 6 (126695877778564) false).map Grid.toRows)
private def box36647_14_gram650_left : Option (Grid 11) := box36647_14_gram650_leftRows.map Grid.ofRows
private theorem box36647_14_gram650_left_eq : splitChild? row36647Orientation.signs box36647_14_gram650_run0 0 0 5 6 (126695877778564) false = box36647_14_gram650_left := by decide +kernel

private def box36647_14_gram650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram650_run0 0 0 5 6 (126695877778564) true).map Grid.toRows)
private def box36647_14_gram650_right : Option (Grid 11) := box36647_14_gram650_rightRows.map Grid.ofRows
private theorem box36647_14_gram650_right_eq : splitChild? row36647Orientation.signs box36647_14_gram650_run0 0 0 5 6 (126695877778564) true = box36647_14_gram650_right := by decide +kernel

private def box36647_14_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram650_left.bind (run row36647Orientation.signs 5 0x61525021a26542652165))).map Grid.toRows)
private def box36647_14_gram651_run0 : Option (Grid 11) := box36647_14_gram651_run0Rows.map Grid.ofRows
private theorem box36647_14_gram651_run0_eq : (box36647_14_gram650_left.bind (run row36647Orientation.signs 5 0x61525021a26542652165)) = box36647_14_gram651_run0 := by decide +kernel

private theorem box36647_14_gram651_run : box36647_14_gram650_left.bind (run row36647Orientation.signs 5 0x61525021a26542652165) = box36647_14_gram651_run0 :=
  box36647_14_gram651_run0_eq

private def box36647_14_gram651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram651_run0 0 0 4 5 (15741129565987) false).map Grid.toRows)
private def box36647_14_gram651_left : Option (Grid 11) := box36647_14_gram651_leftRows.map Grid.ofRows
private theorem box36647_14_gram651_left_eq : splitChild? row36647Orientation.signs box36647_14_gram651_run0 0 0 4 5 (15741129565987) false = box36647_14_gram651_left := by decide +kernel

private def box36647_14_gram651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram651_run0 0 0 4 5 (15741129565987) true).map Grid.toRows)
private def box36647_14_gram651_right : Option (Grid 11) := box36647_14_gram651_rightRows.map Grid.ofRows
private theorem box36647_14_gram651_right_eq : splitChild? row36647Orientation.signs box36647_14_gram651_run0 0 0 4 5 (15741129565987) true = box36647_14_gram651_right := by decide +kernel

private def box36647_14_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram651_left.bind (run row36647Orientation.signs 6 0x86a4a4656052405240515041))).map Grid.toRows)
private def box36647_14_gram652_run0 : Option (Grid 11) := box36647_14_gram652_run0Rows.map Grid.ofRows
private theorem box36647_14_gram652_run0_eq : (box36647_14_gram651_left.bind (run row36647Orientation.signs 6 0x86a4a4656052405240515041)) = box36647_14_gram652_run0 := by decide +kernel

private theorem box36647_14_gram652_run : box36647_14_gram651_left.bind (run row36647Orientation.signs 6 0x86a4a4656052405240515041) = box36647_14_gram652_run0 :=
  box36647_14_gram652_run0_eq

private def box36647_14_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram652_run0 0 0 4 6 (-139024183135517) false).map Grid.toRows)
private def box36647_14_gram652_left : Option (Grid 11) := box36647_14_gram652_leftRows.map Grid.ofRows
private theorem box36647_14_gram652_left_eq : splitChild? row36647Orientation.signs box36647_14_gram652_run0 0 0 4 6 (-139024183135517) false = box36647_14_gram652_left := by decide +kernel

private def box36647_14_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram652_run0 0 0 4 6 (-139024183135517) true).map Grid.toRows)
private def box36647_14_gram652_right : Option (Grid 11) := box36647_14_gram652_rightRows.map Grid.ofRows
private theorem box36647_14_gram652_right_eq : splitChild? row36647Orientation.signs box36647_14_gram652_run0 0 0 4 6 (-139024183135517) true = box36647_14_gram652_right := by decide +kernel

private def box36647_14_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram652_left.bind (run row36647Orientation.signs 5 0x86a440616041a4656194))).map Grid.toRows)
private def box36647_14_gram653_run0 : Option (Grid 11) := box36647_14_gram653_run0Rows.map Grid.ofRows
private theorem box36647_14_gram653_run0_eq : (box36647_14_gram652_left.bind (run row36647Orientation.signs 5 0x86a440616041a4656194)) = box36647_14_gram653_run0 := by decide +kernel

private theorem box36647_14_gram653_run : box36647_14_gram652_left.bind (run row36647Orientation.signs 5 0x86a440616041a4656194) = box36647_14_gram653_run0 :=
  box36647_14_gram653_run0_eq

private def box36647_14_gram653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram653_run0 0 0 5 6 (114367572421611) false).map Grid.toRows)
private def box36647_14_gram653_left : Option (Grid 11) := box36647_14_gram653_leftRows.map Grid.ofRows
private theorem box36647_14_gram653_left_eq : splitChild? row36647Orientation.signs box36647_14_gram653_run0 0 0 5 6 (114367572421611) false = box36647_14_gram653_left := by decide +kernel

private def box36647_14_gram653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram653_run0 0 0 5 6 (114367572421611) true).map Grid.toRows)
private def box36647_14_gram653_right : Option (Grid 11) := box36647_14_gram653_rightRows.map Grid.ofRows
private theorem box36647_14_gram653_right_eq : splitChild? row36647Orientation.signs box36647_14_gram653_run0 0 0 5 6 (114367572421611) true = box36647_14_gram653_right := by decide +kernel

private def box36647_14_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram653_left.bind (run row36647Orientation.signs 8 0x50a2a0625062605260a1a210a09850979075708380738092a07290728742829082a9986470838273a792749280928061904182a992a6a76586a4a96498648764816476547254a052504282a57495a465a2654265a16521659564856491646152))).map Grid.toRows)
private def box36647_14_gram654_run0 : Option (Grid 11) := box36647_14_gram654_run0Rows.map Grid.ofRows
private theorem box36647_14_gram654_run0_eq : (box36647_14_gram653_left.bind (run row36647Orientation.signs 8 0x50a2a0625062605260a1a210a09850979075708380738092a07290728742829082a9986470838273a792749280928061904182a992a6a76586a4a96498648764816476547254a052504282a57495a465a2654265a16521659564856491646152)) = box36647_14_gram654_run0 := by decide +kernel

private def box36647_14_gram654_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram654_run0.bind (run row36647Orientation.signs 8 0x50a2a0625062605260a1a210a09850979075708380738092a07290728742829082a9986470838273a792749280928061904182a992a6a76586a4a96498648764816476547254a052504282a57495a465))).map Grid.toRows)
private def box36647_14_gram654_run8 : Option (Grid 11) := box36647_14_gram654_run8Rows.map Grid.ofRows
private theorem box36647_14_gram654_run8_eq : (box36647_14_gram654_run0.bind (run row36647Orientation.signs 8 0x50a2a0625062605260a1a210a09850979075708380738092a07290728742829082a9986470838273a792749280928061904182a992a6a76586a4a96498648764816476547254a052504282a57495a465)) = box36647_14_gram654_run8 := by decide +kernel

private def box36647_14_gram654_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram654_run8.bind (run row36647Orientation.signs 8 0x50a2a0625062605260a1a210a09850979075708380738092a07290728742829082a9986470838273a792749280928061904182a992a6a76586a4a96498648764))).map Grid.toRows)
private def box36647_14_gram654_run16 : Option (Grid 11) := box36647_14_gram654_run16Rows.map Grid.ofRows
private theorem box36647_14_gram654_run16_eq : (box36647_14_gram654_run8.bind (run row36647Orientation.signs 8 0x50a2a0625062605260a1a210a09850979075708380738092a07290728742829082a9986470838273a792749280928061904182a992a6a76586a4a96498648764)) = box36647_14_gram654_run16 := by decide +kernel

private def box36647_14_gram654_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram654_run16.bind (run row36647Orientation.signs 8 0x50a2a0625062605260a1a210a09850979075708380738092a07290728742829082a9986470838273a792749280928061))).map Grid.toRows)
private def box36647_14_gram654_run24 : Option (Grid 11) := box36647_14_gram654_run24Rows.map Grid.ofRows
private theorem box36647_14_gram654_run24_eq : (box36647_14_gram654_run16.bind (run row36647Orientation.signs 8 0x50a2a0625062605260a1a210a09850979075708380738092a07290728742829082a9986470838273a792749280928061)) = box36647_14_gram654_run24 := by decide +kernel

private def box36647_14_gram654_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram654_run24.bind (run row36647Orientation.signs 8 0x50a2a0625062605260a1a210a09850979075708380738092a072907287428290))).map Grid.toRows)
private def box36647_14_gram654_run32 : Option (Grid 11) := box36647_14_gram654_run32Rows.map Grid.ofRows
private theorem box36647_14_gram654_run32_eq : (box36647_14_gram654_run24.bind (run row36647Orientation.signs 8 0x50a2a0625062605260a1a210a09850979075708380738092a072907287428290)) = box36647_14_gram654_run32 := by decide +kernel

private def box36647_14_gram654_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram654_run32.bind (run row36647Orientation.signs 8 0x50a2a0625062605260a1a210a0985097))).map Grid.toRows)
private def box36647_14_gram654_run40 : Option (Grid 11) := box36647_14_gram654_run40Rows.map Grid.ofRows
private theorem box36647_14_gram654_run40_eq : (box36647_14_gram654_run32.bind (run row36647Orientation.signs 8 0x50a2a0625062605260a1a210a0985097)) = box36647_14_gram654_run40 := by decide +kernel

private theorem box36647_14_gram654_run : box36647_14_gram653_left.bind (run row36647Orientation.signs 48 0x50a2a0625062605260a1a210a09850979075708380738092a07290728742829082a9986470838273a792749280928061904182a992a6a76586a4a96498648764816476547254a052504282a57495a465a2654265a16521659564856491646152) = box36647_14_gram654_run40 :=
  run_from_eq row36647Orientation.signs 8 40 0x50a2a0625062605260a1a210a09850979075708380738092a07290728742829082a9986470838273a792749280928061904182a992a6a76586a4a96498648764816476547254a052504282a57495a465a2654265a16521659564856491646152 box36647_14_gram654_run0_eq (run_from_eq row36647Orientation.signs 8 32 0x50a2a0625062605260a1a210a09850979075708380738092a07290728742829082a9986470838273a792749280928061904182a992a6a76586a4a96498648764816476547254a052504282a57495a465 box36647_14_gram654_run8_eq (run_from_eq row36647Orientation.signs 8 24 0x50a2a0625062605260a1a210a09850979075708380738092a07290728742829082a9986470838273a792749280928061904182a992a6a76586a4a96498648764 box36647_14_gram654_run16_eq (run_from_eq row36647Orientation.signs 8 16 0x50a2a0625062605260a1a210a09850979075708380738092a07290728742829082a9986470838273a792749280928061 box36647_14_gram654_run24_eq (run_from_eq row36647Orientation.signs 8 8 0x50a2a0625062605260a1a210a09850979075708380738092a072907287428290 box36647_14_gram654_run32_eq (box36647_14_gram654_run40_eq)))))

def box36647_14_gram654 : Tree 11 := .close 48 0x50a2a0625062605260a1a210a09850979075708380738092a07290728742829082a9986470838273a792749280928061904182a992a6a76586a4a96498648764816476547254a052504282a57495a465a2654265a16521659564856491646152
private theorem box36647_14_gram654_checked : box36647_14_gram654.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram653_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram654_run (by decide +kernel)

private def box36647_14_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram653_right.bind (run row36647Orientation.signs 8 0x21a0a120a09890757083807387428290821082a99864816492547254a052504290418210421080a9a09886a4a084a9649864a05250428061406190417495a465a2654265a165216595649164816461526052))).map Grid.toRows)
private def box36647_14_gram655_run0 : Option (Grid 11) := box36647_14_gram655_run0Rows.map Grid.ofRows
private theorem box36647_14_gram655_run0_eq : (box36647_14_gram653_right.bind (run row36647Orientation.signs 8 0x21a0a120a09890757083807387428290821082a99864816492547254a052504290418210421080a9a09886a4a084a9649864a05250428061406190417495a465a2654265a165216595649164816461526052)) = box36647_14_gram655_run0 := by decide +kernel

private def box36647_14_gram655_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram655_run0.bind (run row36647Orientation.signs 8 0x21a0a120a09890757083807387428290821082a99864816492547254a052504290418210421080a9a09886a4a084a9649864a05250428061406190417495a465a265))).map Grid.toRows)
private def box36647_14_gram655_run8 : Option (Grid 11) := box36647_14_gram655_run8Rows.map Grid.ofRows
private theorem box36647_14_gram655_run8_eq : (box36647_14_gram655_run0.bind (run row36647Orientation.signs 8 0x21a0a120a09890757083807387428290821082a99864816492547254a052504290418210421080a9a09886a4a084a9649864a05250428061406190417495a465a265)) = box36647_14_gram655_run8 := by decide +kernel

private def box36647_14_gram655_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram655_run8.bind (run row36647Orientation.signs 8 0x21a0a120a09890757083807387428290821082a99864816492547254a052504290418210421080a9a09886a4a084a9649864))).map Grid.toRows)
private def box36647_14_gram655_run16 : Option (Grid 11) := box36647_14_gram655_run16Rows.map Grid.ofRows
private theorem box36647_14_gram655_run16_eq : (box36647_14_gram655_run8.bind (run row36647Orientation.signs 8 0x21a0a120a09890757083807387428290821082a99864816492547254a052504290418210421080a9a09886a4a084a9649864)) = box36647_14_gram655_run16 := by decide +kernel

private def box36647_14_gram655_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram655_run16.bind (run row36647Orientation.signs 8 0x21a0a120a09890757083807387428290821082a99864816492547254a05250429041))).map Grid.toRows)
private def box36647_14_gram655_run24 : Option (Grid 11) := box36647_14_gram655_run24Rows.map Grid.ofRows
private theorem box36647_14_gram655_run24_eq : (box36647_14_gram655_run16.bind (run row36647Orientation.signs 8 0x21a0a120a09890757083807387428290821082a99864816492547254a05250429041)) = box36647_14_gram655_run24 := by decide +kernel

private def box36647_14_gram655_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram655_run24.bind (run row36647Orientation.signs 8 0x21a0a120a098907570838073874282908210))).map Grid.toRows)
private def box36647_14_gram655_run32 : Option (Grid 11) := box36647_14_gram655_run32Rows.map Grid.ofRows
private theorem box36647_14_gram655_run32_eq : (box36647_14_gram655_run24.bind (run row36647Orientation.signs 8 0x21a0a120a098907570838073874282908210)) = box36647_14_gram655_run32 := by decide +kernel

private def box36647_14_gram655_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram655_run32.bind (run row36647Orientation.signs 1 0x21a0))).map Grid.toRows)
private def box36647_14_gram655_run40 : Option (Grid 11) := box36647_14_gram655_run40Rows.map Grid.ofRows
private theorem box36647_14_gram655_run40_eq : (box36647_14_gram655_run32.bind (run row36647Orientation.signs 1 0x21a0)) = box36647_14_gram655_run40 := by decide +kernel

private theorem box36647_14_gram655_run : box36647_14_gram653_right.bind (run row36647Orientation.signs 41 0x21a0a120a09890757083807387428290821082a99864816492547254a052504290418210421080a9a09886a4a084a9649864a05250428061406190417495a465a2654265a165216595649164816461526052) = box36647_14_gram655_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x21a0a120a09890757083807387428290821082a99864816492547254a052504290418210421080a9a09886a4a084a9649864a05250428061406190417495a465a2654265a165216595649164816461526052 box36647_14_gram655_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x21a0a120a09890757083807387428290821082a99864816492547254a052504290418210421080a9a09886a4a084a9649864a05250428061406190417495a465a265 box36647_14_gram655_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x21a0a120a09890757083807387428290821082a99864816492547254a052504290418210421080a9a09886a4a084a9649864 box36647_14_gram655_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x21a0a120a09890757083807387428290821082a99864816492547254a05250429041 box36647_14_gram655_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x21a0a120a098907570838073874282908210 box36647_14_gram655_run32_eq (box36647_14_gram655_run40_eq)))))

def box36647_14_gram655 : Tree 11 := .close 41 0x21a0a120a09890757083807387428290821082a99864816492547254a052504290418210421080a9a09886a4a084a9649864a05250428061406190417495a465a2654265a165216595649164816461526052
private theorem box36647_14_gram655_checked : box36647_14_gram655.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram653_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram655_run (by decide +kernel)

def box36647_14_gram653 : Tree 11 := .split 5 0x86a440616041a4656194 5 6 (114367572421611) box36647_14_gram654 box36647_14_gram655
private theorem box36647_14_gram653_checked : box36647_14_gram653.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram652_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram653_run box36647_14_gram653_left_eq box36647_14_gram653_right_eq box36647_14_gram654_checked box36647_14_gram655_checked

private def box36647_14_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram652_right.bind (run row36647Orientation.signs 8 0x806143a890414210a964986486a1a06140616041a465619491648164))).map Grid.toRows)
private def box36647_14_gram656_run0 : Option (Grid 11) := box36647_14_gram656_run0Rows.map Grid.ofRows
private theorem box36647_14_gram656_run0_eq : (box36647_14_gram652_right.bind (run row36647Orientation.signs 8 0x806143a890414210a964986486a1a06140616041a465619491648164)) = box36647_14_gram656_run0 := by decide +kernel

private def box36647_14_gram656_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram656_run0.bind (run row36647Orientation.signs 6 0x806143a890414210a9649864))).map Grid.toRows)
private def box36647_14_gram656_run8 : Option (Grid 11) := box36647_14_gram656_run8Rows.map Grid.ofRows
private theorem box36647_14_gram656_run8_eq : (box36647_14_gram656_run0.bind (run row36647Orientation.signs 6 0x806143a890414210a9649864)) = box36647_14_gram656_run8 := by decide +kernel

private theorem box36647_14_gram656_run : box36647_14_gram652_right.bind (run row36647Orientation.signs 14 0x806143a890414210a964986486a1a06140616041a465619491648164) = box36647_14_gram656_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x806143a890414210a964986486a1a06140616041a465619491648164 box36647_14_gram656_run0_eq (box36647_14_gram656_run8_eq)

private def box36647_14_gram656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram656_run8 0 0 5 6 (114367572421611) false).map Grid.toRows)
private def box36647_14_gram656_left : Option (Grid 11) := box36647_14_gram656_leftRows.map Grid.ofRows
private theorem box36647_14_gram656_left_eq : splitChild? row36647Orientation.signs box36647_14_gram656_run8 0 0 5 6 (114367572421611) false = box36647_14_gram656_left := by decide +kernel

private def box36647_14_gram656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram656_run8 0 0 5 6 (114367572421611) true).map Grid.toRows)
private def box36647_14_gram656_right : Option (Grid 11) := box36647_14_gram656_rightRows.map Grid.ofRows
private theorem box36647_14_gram656_right_eq : splitChild? row36647Orientation.signs box36647_14_gram656_run8 0 0 5 6 (114367572421611) true = box36647_14_gram656_right := by decide +kernel

private def box36647_14_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram656_left.bind (run row36647Orientation.signs 8 0xa08380738792a372a052a381a790829032708160a7503120a098509792a690753274a96498647254708380734382a06250626052874286a1806150616041829082a992a682a57495a465a2654265a1659564856481646152))).map Grid.toRows)
private def box36647_14_gram657_run0 : Option (Grid 11) := box36647_14_gram657_run0Rows.map Grid.ofRows
private theorem box36647_14_gram657_run0_eq : (box36647_14_gram656_left.bind (run row36647Orientation.signs 8 0xa08380738792a372a052a381a790829032708160a7503120a098509792a690753274a96498647254708380734382a06250626052874286a1806150616041829082a992a682a57495a465a2654265a1659564856481646152)) = box36647_14_gram657_run0 := by decide +kernel

private def box36647_14_gram657_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram657_run0.bind (run row36647Orientation.signs 8 0xa08380738792a372a052a381a790829032708160a7503120a098509792a690753274a96498647254708380734382a06250626052874286a1806150616041829082a992a682a57495))).map Grid.toRows)
private def box36647_14_gram657_run8 : Option (Grid 11) := box36647_14_gram657_run8Rows.map Grid.ofRows
private theorem box36647_14_gram657_run8_eq : (box36647_14_gram657_run0.bind (run row36647Orientation.signs 8 0xa08380738792a372a052a381a790829032708160a7503120a098509792a690753274a96498647254708380734382a06250626052874286a1806150616041829082a992a682a57495)) = box36647_14_gram657_run8 := by decide +kernel

private def box36647_14_gram657_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram657_run8.bind (run row36647Orientation.signs 8 0xa08380738792a372a052a381a790829032708160a7503120a098509792a690753274a96498647254708380734382a06250626052874286a1))).map Grid.toRows)
private def box36647_14_gram657_run16 : Option (Grid 11) := box36647_14_gram657_run16Rows.map Grid.ofRows
private theorem box36647_14_gram657_run16_eq : (box36647_14_gram657_run8.bind (run row36647Orientation.signs 8 0xa08380738792a372a052a381a790829032708160a7503120a098509792a690753274a96498647254708380734382a06250626052874286a1)) = box36647_14_gram657_run16 := by decide +kernel

private def box36647_14_gram657_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram657_run16.bind (run row36647Orientation.signs 8 0xa08380738792a372a052a381a790829032708160a7503120a098509792a690753274a96498647254))).map Grid.toRows)
private def box36647_14_gram657_run24 : Option (Grid 11) := box36647_14_gram657_run24Rows.map Grid.ofRows
private theorem box36647_14_gram657_run24_eq : (box36647_14_gram657_run16.bind (run row36647Orientation.signs 8 0xa08380738792a372a052a381a790829032708160a7503120a098509792a690753274a96498647254)) = box36647_14_gram657_run24 := by decide +kernel

private def box36647_14_gram657_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram657_run24.bind (run row36647Orientation.signs 8 0xa08380738792a372a052a381a790829032708160a7503120))).map Grid.toRows)
private def box36647_14_gram657_run32 : Option (Grid 11) := box36647_14_gram657_run32Rows.map Grid.ofRows
private theorem box36647_14_gram657_run32_eq : (box36647_14_gram657_run24.bind (run row36647Orientation.signs 8 0xa08380738792a372a052a381a790829032708160a7503120)) = box36647_14_gram657_run32 := by decide +kernel

private def box36647_14_gram657_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram657_run32.bind (run row36647Orientation.signs 4 0xa08380738792a372))).map Grid.toRows)
private def box36647_14_gram657_run40 : Option (Grid 11) := box36647_14_gram657_run40Rows.map Grid.ofRows
private theorem box36647_14_gram657_run40_eq : (box36647_14_gram657_run32.bind (run row36647Orientation.signs 4 0xa08380738792a372)) = box36647_14_gram657_run40 := by decide +kernel

private theorem box36647_14_gram657_run : box36647_14_gram656_left.bind (run row36647Orientation.signs 44 0xa08380738792a372a052a381a790829032708160a7503120a098509792a690753274a96498647254708380734382a06250626052874286a1806150616041829082a992a682a57495a465a2654265a1659564856481646152) = box36647_14_gram657_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0xa08380738792a372a052a381a790829032708160a7503120a098509792a690753274a96498647254708380734382a06250626052874286a1806150616041829082a992a682a57495a465a2654265a1659564856481646152 box36647_14_gram657_run0_eq (run_from_eq row36647Orientation.signs 8 28 0xa08380738792a372a052a381a790829032708160a7503120a098509792a690753274a96498647254708380734382a06250626052874286a1806150616041829082a992a682a57495 box36647_14_gram657_run8_eq (run_from_eq row36647Orientation.signs 8 20 0xa08380738792a372a052a381a790829032708160a7503120a098509792a690753274a96498647254708380734382a06250626052874286a1 box36647_14_gram657_run16_eq (run_from_eq row36647Orientation.signs 8 12 0xa08380738792a372a052a381a790829032708160a7503120a098509792a690753274a96498647254 box36647_14_gram657_run24_eq (run_from_eq row36647Orientation.signs 8 4 0xa08380738792a372a052a381a790829032708160a7503120 box36647_14_gram657_run32_eq (box36647_14_gram657_run40_eq)))))

def box36647_14_gram657 : Tree 11 := .close 44 0xa08380738792a372a052a381a790829032708160a7503120a098509792a690753274a96498647254708380734382a06250626052874286a1806150616041829082a992a682a57495a465a2654265a1659564856481646152
private theorem box36647_14_gram657_checked : box36647_14_gram657.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram656_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram657_run (by decide +kernel)

private def box36647_14_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram656_right.bind (run row36647Orientation.signs 8 0xa120a210a0988096a065a964986490546054807350626052874286a1506140618290821082a980a990a8a09892a682a57495a465a2654265a1652165a065956481646054a0625062615260525061))).map Grid.toRows)
private def box36647_14_gram658_run0 : Option (Grid 11) := box36647_14_gram658_run0Rows.map Grid.ofRows
private theorem box36647_14_gram658_run0_eq : (box36647_14_gram656_right.bind (run row36647Orientation.signs 8 0xa120a210a0988096a065a964986490546054807350626052874286a1506140618290821082a980a990a8a09892a682a57495a465a2654265a1652165a065956481646054a0625062615260525061)) = box36647_14_gram658_run0 := by decide +kernel

private def box36647_14_gram658_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram658_run0.bind (run row36647Orientation.signs 8 0xa120a210a0988096a065a964986490546054807350626052874286a1506140618290821082a980a990a8a09892a682a57495a465a2654265a1652165a065))).map Grid.toRows)
private def box36647_14_gram658_run8 : Option (Grid 11) := box36647_14_gram658_run8Rows.map Grid.ofRows
private theorem box36647_14_gram658_run8_eq : (box36647_14_gram658_run0.bind (run row36647Orientation.signs 8 0xa120a210a0988096a065a964986490546054807350626052874286a1506140618290821082a980a990a8a09892a682a57495a465a2654265a1652165a065)) = box36647_14_gram658_run8 := by decide +kernel

private def box36647_14_gram658_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram658_run8.bind (run row36647Orientation.signs 8 0xa120a210a0988096a065a964986490546054807350626052874286a1506140618290821082a980a990a8a09892a6))).map Grid.toRows)
private def box36647_14_gram658_run16 : Option (Grid 11) := box36647_14_gram658_run16Rows.map Grid.ofRows
private theorem box36647_14_gram658_run16_eq : (box36647_14_gram658_run8.bind (run row36647Orientation.signs 8 0xa120a210a0988096a065a964986490546054807350626052874286a1506140618290821082a980a990a8a09892a6)) = box36647_14_gram658_run16 := by decide +kernel

private def box36647_14_gram658_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram658_run16.bind (run row36647Orientation.signs 8 0xa120a210a0988096a065a964986490546054807350626052874286a15061))).map Grid.toRows)
private def box36647_14_gram658_run24 : Option (Grid 11) := box36647_14_gram658_run24Rows.map Grid.ofRows
private theorem box36647_14_gram658_run24_eq : (box36647_14_gram658_run16.bind (run row36647Orientation.signs 8 0xa120a210a0988096a065a964986490546054807350626052874286a15061)) = box36647_14_gram658_run24 := by decide +kernel

private def box36647_14_gram658_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram658_run24.bind (run row36647Orientation.signs 7 0xa120a210a0988096a065a9649864))).map Grid.toRows)
private def box36647_14_gram658_run32 : Option (Grid 11) := box36647_14_gram658_run32Rows.map Grid.ofRows
private theorem box36647_14_gram658_run32_eq : (box36647_14_gram658_run24.bind (run row36647Orientation.signs 7 0xa120a210a0988096a065a9649864)) = box36647_14_gram658_run32 := by decide +kernel

private theorem box36647_14_gram658_run : box36647_14_gram656_right.bind (run row36647Orientation.signs 39 0xa120a210a0988096a065a964986490546054807350626052874286a1506140618290821082a980a990a8a09892a682a57495a465a2654265a1652165a065956481646054a0625062615260525061) = box36647_14_gram658_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0xa120a210a0988096a065a964986490546054807350626052874286a1506140618290821082a980a990a8a09892a682a57495a465a2654265a1652165a065956481646054a0625062615260525061 box36647_14_gram658_run0_eq (run_from_eq row36647Orientation.signs 8 23 0xa120a210a0988096a065a964986490546054807350626052874286a1506140618290821082a980a990a8a09892a682a57495a465a2654265a1652165a065 box36647_14_gram658_run8_eq (run_from_eq row36647Orientation.signs 8 15 0xa120a210a0988096a065a964986490546054807350626052874286a1506140618290821082a980a990a8a09892a6 box36647_14_gram658_run16_eq (run_from_eq row36647Orientation.signs 8 7 0xa120a210a0988096a065a964986490546054807350626052874286a15061 box36647_14_gram658_run24_eq (box36647_14_gram658_run32_eq))))

def box36647_14_gram658 : Tree 11 := .close 39 0xa120a210a0988096a065a964986490546054807350626052874286a1506140618290821082a980a990a8a09892a682a57495a465a2654265a1652165a065956481646054a0625062615260525061
private theorem box36647_14_gram658_checked : box36647_14_gram658.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram656_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram658_run (by decide +kernel)

def box36647_14_gram656 : Tree 11 := .split 14 0x806143a890414210a964986486a1a06140616041a465619491648164 5 6 (114367572421611) box36647_14_gram657 box36647_14_gram658
private theorem box36647_14_gram656_checked : box36647_14_gram656.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram652_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram656_run box36647_14_gram656_left_eq box36647_14_gram656_right_eq box36647_14_gram657_checked box36647_14_gram658_checked

def box36647_14_gram652 : Tree 11 := .split 6 0x86a4a4656052405240515041 4 6 (-139024183135517) box36647_14_gram653 box36647_14_gram656
private theorem box36647_14_gram652_checked : box36647_14_gram652.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram651_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram652_run box36647_14_gram652_left_eq box36647_14_gram652_right_eq box36647_14_gram653_checked box36647_14_gram656_checked

private def box36647_14_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram651_right.bind (run row36647Orientation.signs 8 0x5210509721a6a2657083809298428742925195416541904180415021402182a981a992a621a682a57495a2654265a165a96498649564856491646154a45264526152654242514051))).map Grid.toRows)
private def box36647_14_gram659_run0 : Option (Grid 11) := box36647_14_gram659_run0Rows.map Grid.ofRows
private theorem box36647_14_gram659_run0_eq : (box36647_14_gram651_right.bind (run row36647Orientation.signs 8 0x5210509721a6a2657083809298428742925195416541904180415021402182a981a992a621a682a57495a2654265a165a96498649564856491646154a45264526152654242514051)) = box36647_14_gram659_run0 := by decide +kernel

private def box36647_14_gram659_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram659_run0.bind (run row36647Orientation.signs 8 0x5210509721a6a2657083809298428742925195416541904180415021402182a981a992a621a682a57495a2654265a165a964986495648564))).map Grid.toRows)
private def box36647_14_gram659_run8 : Option (Grid 11) := box36647_14_gram659_run8Rows.map Grid.ofRows
private theorem box36647_14_gram659_run8_eq : (box36647_14_gram659_run0.bind (run row36647Orientation.signs 8 0x5210509721a6a2657083809298428742925195416541904180415021402182a981a992a621a682a57495a2654265a165a964986495648564)) = box36647_14_gram659_run8 := by decide +kernel

private def box36647_14_gram659_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram659_run8.bind (run row36647Orientation.signs 8 0x5210509721a6a2657083809298428742925195416541904180415021402182a981a992a621a682a5))).map Grid.toRows)
private def box36647_14_gram659_run16 : Option (Grid 11) := box36647_14_gram659_run16Rows.map Grid.ofRows
private theorem box36647_14_gram659_run16_eq : (box36647_14_gram659_run8.bind (run row36647Orientation.signs 8 0x5210509721a6a2657083809298428742925195416541904180415021402182a981a992a621a682a5)) = box36647_14_gram659_run16 := by decide +kernel

private def box36647_14_gram659_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram659_run16.bind (run row36647Orientation.signs 8 0x5210509721a6a26570838092984287429251954165419041))).map Grid.toRows)
private def box36647_14_gram659_run24 : Option (Grid 11) := box36647_14_gram659_run24Rows.map Grid.ofRows
private theorem box36647_14_gram659_run24_eq : (box36647_14_gram659_run16.bind (run row36647Orientation.signs 8 0x5210509721a6a26570838092984287429251954165419041)) = box36647_14_gram659_run24 := by decide +kernel

private def box36647_14_gram659_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram659_run24.bind (run row36647Orientation.signs 4 0x5210509721a6a265))).map Grid.toRows)
private def box36647_14_gram659_run32 : Option (Grid 11) := box36647_14_gram659_run32Rows.map Grid.ofRows
private theorem box36647_14_gram659_run32_eq : (box36647_14_gram659_run24.bind (run row36647Orientation.signs 4 0x5210509721a6a265)) = box36647_14_gram659_run32 := by decide +kernel

private theorem box36647_14_gram659_run : box36647_14_gram651_right.bind (run row36647Orientation.signs 36 0x5210509721a6a2657083809298428742925195416541904180415021402182a981a992a621a682a57495a2654265a165a96498649564856491646154a45264526152654242514051) = box36647_14_gram659_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x5210509721a6a2657083809298428742925195416541904180415021402182a981a992a621a682a57495a2654265a165a96498649564856491646154a45264526152654242514051 box36647_14_gram659_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x5210509721a6a2657083809298428742925195416541904180415021402182a981a992a621a682a57495a2654265a165a964986495648564 box36647_14_gram659_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x5210509721a6a2657083809298428742925195416541904180415021402182a981a992a621a682a5 box36647_14_gram659_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x5210509721a6a26570838092984287429251954165419041 box36647_14_gram659_run24_eq (box36647_14_gram659_run32_eq))))

def box36647_14_gram659 : Tree 11 := .close 36 0x5210509721a6a2657083809298428742925195416541904180415021402182a981a992a621a682a57495a2654265a165a96498649564856491646154a45264526152654242514051
private theorem box36647_14_gram659_checked : box36647_14_gram659.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram651_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram659_run (by decide +kernel)

def box36647_14_gram651 : Tree 11 := .split 5 0x61525021a26542652165 4 5 (15741129565987) box36647_14_gram652 box36647_14_gram659
private theorem box36647_14_gram651_checked : box36647_14_gram651.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram650_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram651_run box36647_14_gram651_left_eq box36647_14_gram651_right_eq box36647_14_gram652_checked box36647_14_gram659_checked

private def box36647_14_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram650_right.bind (run row36647Orientation.signs 4 0x6152426521655062))).map Grid.toRows)
private def box36647_14_gram660_run0 : Option (Grid 11) := box36647_14_gram660_run0Rows.map Grid.ofRows
private theorem box36647_14_gram660_run0_eq : (box36647_14_gram650_right.bind (run row36647Orientation.signs 4 0x6152426521655062)) = box36647_14_gram660_run0 := by decide +kernel

private theorem box36647_14_gram660_run : box36647_14_gram650_right.bind (run row36647Orientation.signs 4 0x6152426521655062) = box36647_14_gram660_run0 :=
  box36647_14_gram660_run0_eq

private def box36647_14_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram660_run0 0 0 4 5 (15741129565987) false).map Grid.toRows)
private def box36647_14_gram660_left : Option (Grid 11) := box36647_14_gram660_leftRows.map Grid.ofRows
private theorem box36647_14_gram660_left_eq : splitChild? row36647Orientation.signs box36647_14_gram660_run0 0 0 4 5 (15741129565987) false = box36647_14_gram660_left := by decide +kernel

private def box36647_14_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram660_run0 0 0 4 5 (15741129565987) true).map Grid.toRows)
private def box36647_14_gram660_right : Option (Grid 11) := box36647_14_gram660_rightRows.map Grid.ofRows
private theorem box36647_14_gram660_right_eq : splitChild? row36647Orientation.signs box36647_14_gram660_run0 0 0 4 5 (15741129565987) true = box36647_14_gram660_right := by decide +kernel

private def box36647_14_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram660_left.bind (run row36647Orientation.signs 5 0x60524052425140515041))).map Grid.toRows)
private def box36647_14_gram661_run0 : Option (Grid 11) := box36647_14_gram661_run0Rows.map Grid.ofRows
private theorem box36647_14_gram661_run0_eq : (box36647_14_gram660_left.bind (run row36647Orientation.signs 5 0x60524052425140515041)) = box36647_14_gram661_run0 := by decide +kernel

private theorem box36647_14_gram661_run : box36647_14_gram660_left.bind (run row36647Orientation.signs 5 0x60524052425140515041) = box36647_14_gram661_run0 :=
  box36647_14_gram661_run0_eq

private def box36647_14_gram661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram661_run0 0 0 4 6 (-139024183135517) false).map Grid.toRows)
private def box36647_14_gram661_left : Option (Grid 11) := box36647_14_gram661_leftRows.map Grid.ofRows
private theorem box36647_14_gram661_left_eq : splitChild? row36647Orientation.signs box36647_14_gram661_run0 0 0 4 6 (-139024183135517) false = box36647_14_gram661_left := by decide +kernel

private def box36647_14_gram661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram661_run0 0 0 4 6 (-139024183135517) true).map Grid.toRows)
private def box36647_14_gram661_right : Option (Grid 11) := box36647_14_gram661_rightRows.map Grid.ofRows
private theorem box36647_14_gram661_right_eq : splitChild? row36647Orientation.signs box36647_14_gram661_run0 0 0 4 6 (-139024183135517) true = box36647_14_gram661_right := by decide +kernel

private def box36647_14_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram661_left.bind (run row36647Orientation.signs 6 0x4210986486a44061a4656194))).map Grid.toRows)
private def box36647_14_gram662_run0 : Option (Grid 11) := box36647_14_gram662_run0Rows.map Grid.ofRows
private theorem box36647_14_gram662_run0_eq : (box36647_14_gram661_left.bind (run row36647Orientation.signs 6 0x4210986486a44061a4656194)) = box36647_14_gram662_run0 := by decide +kernel

private theorem box36647_14_gram662_run : box36647_14_gram661_left.bind (run row36647Orientation.signs 6 0x4210986486a44061a4656194) = box36647_14_gram662_run0 :=
  box36647_14_gram662_run0_eq

private def box36647_14_gram662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram662_run0 0 0 5 6 (139024183135517) false).map Grid.toRows)
private def box36647_14_gram662_left : Option (Grid 11) := box36647_14_gram662_leftRows.map Grid.ofRows
private theorem box36647_14_gram662_left_eq : splitChild? row36647Orientation.signs box36647_14_gram662_run0 0 0 5 6 (139024183135517) false = box36647_14_gram662_left := by decide +kernel

private def box36647_14_gram662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram662_run0 0 0 5 6 (139024183135517) true).map Grid.toRows)
private def box36647_14_gram662_right : Option (Grid 11) := box36647_14_gram662_rightRows.map Grid.ofRows
private theorem box36647_14_gram662_right_eq : splitChild? row36647Orientation.signs box36647_14_gram662_run0 0 0 5 6 (139024183135517) true = box36647_14_gram662_right := by decide +kernel

private def box36647_14_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram662_left.bind (run row36647Orientation.signs 8 0x21a5a120a0988096a06586a4a084a96498646052504286a18061506190416041a465a2654265a1652165916481646152))).map Grid.toRows)
private def box36647_14_gram663_run0 : Option (Grid 11) := box36647_14_gram663_run0Rows.map Grid.ofRows
private theorem box36647_14_gram663_run0_eq : (box36647_14_gram662_left.bind (run row36647Orientation.signs 8 0x21a5a120a0988096a06586a4a084a96498646052504286a18061506190416041a465a2654265a1652165916481646152)) = box36647_14_gram663_run0 := by decide +kernel

private def box36647_14_gram663_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram663_run0.bind (run row36647Orientation.signs 8 0x21a5a120a0988096a06586a4a084a96498646052504286a18061506190416041))).map Grid.toRows)
private def box36647_14_gram663_run8 : Option (Grid 11) := box36647_14_gram663_run8Rows.map Grid.ofRows
private theorem box36647_14_gram663_run8_eq : (box36647_14_gram663_run0.bind (run row36647Orientation.signs 8 0x21a5a120a0988096a06586a4a084a96498646052504286a18061506190416041)) = box36647_14_gram663_run8 := by decide +kernel

private def box36647_14_gram663_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram663_run8.bind (run row36647Orientation.signs 8 0x21a5a120a0988096a06586a4a084a964))).map Grid.toRows)
private def box36647_14_gram663_run16 : Option (Grid 11) := box36647_14_gram663_run16Rows.map Grid.ofRows
private theorem box36647_14_gram663_run16_eq : (box36647_14_gram663_run8.bind (run row36647Orientation.signs 8 0x21a5a120a0988096a06586a4a084a964)) = box36647_14_gram663_run16 := by decide +kernel

private theorem box36647_14_gram663_run : box36647_14_gram662_left.bind (run row36647Orientation.signs 24 0x21a5a120a0988096a06586a4a084a96498646052504286a18061506190416041a465a2654265a1652165916481646152) = box36647_14_gram663_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x21a5a120a0988096a06586a4a084a96498646052504286a18061506190416041a465a2654265a1652165916481646152 box36647_14_gram663_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x21a5a120a0988096a06586a4a084a96498646052504286a18061506190416041 box36647_14_gram663_run8_eq (box36647_14_gram663_run16_eq))

def box36647_14_gram663 : Tree 11 := .close 24 0x21a5a120a0988096a06586a4a084a96498646052504286a18061506190416041a465a2654265a1652165916481646152
private theorem box36647_14_gram663_checked : box36647_14_gram663.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram662_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram663_run (by decide +kernel)

private def box36647_14_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram662_right.bind (run row36647Orientation.signs 8 0x204121a0a0988096a165a06586a4a084a964905461525042806140619041a465a2654265216581949564916461526052))).map Grid.toRows)
private def box36647_14_gram664_run0 : Option (Grid 11) := box36647_14_gram664_run0Rows.map Grid.ofRows
private theorem box36647_14_gram664_run0_eq : (box36647_14_gram662_right.bind (run row36647Orientation.signs 8 0x204121a0a0988096a165a06586a4a084a964905461525042806140619041a465a2654265216581949564916461526052)) = box36647_14_gram664_run0 := by decide +kernel

private def box36647_14_gram664_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram664_run0.bind (run row36647Orientation.signs 8 0x204121a0a0988096a165a06586a4a084a964905461525042806140619041a465))).map Grid.toRows)
private def box36647_14_gram664_run8 : Option (Grid 11) := box36647_14_gram664_run8Rows.map Grid.ofRows
private theorem box36647_14_gram664_run8_eq : (box36647_14_gram664_run0.bind (run row36647Orientation.signs 8 0x204121a0a0988096a165a06586a4a084a964905461525042806140619041a465)) = box36647_14_gram664_run8 := by decide +kernel

private def box36647_14_gram664_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram664_run8.bind (run row36647Orientation.signs 8 0x204121a0a0988096a165a06586a4a084))).map Grid.toRows)
private def box36647_14_gram664_run16 : Option (Grid 11) := box36647_14_gram664_run16Rows.map Grid.ofRows
private theorem box36647_14_gram664_run16_eq : (box36647_14_gram664_run8.bind (run row36647Orientation.signs 8 0x204121a0a0988096a165a06586a4a084)) = box36647_14_gram664_run16 := by decide +kernel

private theorem box36647_14_gram664_run : box36647_14_gram662_right.bind (run row36647Orientation.signs 24 0x204121a0a0988096a165a06586a4a084a964905461525042806140619041a465a2654265216581949564916461526052) = box36647_14_gram664_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x204121a0a0988096a165a06586a4a084a964905461525042806140619041a465a2654265216581949564916461526052 box36647_14_gram664_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x204121a0a0988096a165a06586a4a084a964905461525042806140619041a465 box36647_14_gram664_run8_eq (box36647_14_gram664_run16_eq))

def box36647_14_gram664 : Tree 11 := .close 24 0x204121a0a0988096a165a06586a4a084a964905461525042806140619041a465a2654265216581949564916461526052
private theorem box36647_14_gram664_checked : box36647_14_gram664.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram662_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram664_run (by decide +kernel)

def box36647_14_gram662 : Tree 11 := .split 6 0x4210986486a44061a4656194 5 6 (139024183135517) box36647_14_gram663 box36647_14_gram664
private theorem box36647_14_gram662_checked : box36647_14_gram662.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram661_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram662_run box36647_14_gram662_left_eq box36647_14_gram662_right_eq box36647_14_gram663_checked box36647_14_gram664_checked

private def box36647_14_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram661_right.bind (run row36647Orientation.signs 8 0x21a0a0988096a265a1652165a06586a4a964986490546054a062506264526152605265425061904160414210a46586a461949564916464526152654240614210a46561944061))).map Grid.toRows)
private def box36647_14_gram665_run0 : Option (Grid 11) := box36647_14_gram665_run0Rows.map Grid.ofRows
private theorem box36647_14_gram665_run0_eq : (box36647_14_gram661_right.bind (run row36647Orientation.signs 8 0x21a0a0988096a265a1652165a06586a4a964986490546054a062506264526152605265425061904160414210a46586a461949564916464526152654240614210a46561944061)) = box36647_14_gram665_run0 := by decide +kernel

private def box36647_14_gram665_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram665_run0.bind (run row36647Orientation.signs 8 0x21a0a0988096a265a1652165a06586a4a964986490546054a062506264526152605265425061904160414210a46586a4619495649164))).map Grid.toRows)
private def box36647_14_gram665_run8 : Option (Grid 11) := box36647_14_gram665_run8Rows.map Grid.ofRows
private theorem box36647_14_gram665_run8_eq : (box36647_14_gram665_run0.bind (run row36647Orientation.signs 8 0x21a0a0988096a265a1652165a06586a4a964986490546054a062506264526152605265425061904160414210a46586a4619495649164)) = box36647_14_gram665_run8 := by decide +kernel

private def box36647_14_gram665_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram665_run8.bind (run row36647Orientation.signs 8 0x21a0a0988096a265a1652165a06586a4a964986490546054a062506264526152605265425061))).map Grid.toRows)
private def box36647_14_gram665_run16 : Option (Grid 11) := box36647_14_gram665_run16Rows.map Grid.ofRows
private theorem box36647_14_gram665_run16_eq : (box36647_14_gram665_run8.bind (run row36647Orientation.signs 8 0x21a0a0988096a265a1652165a06586a4a964986490546054a062506264526152605265425061)) = box36647_14_gram665_run16 := by decide +kernel

private def box36647_14_gram665_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram665_run16.bind (run row36647Orientation.signs 8 0x21a0a0988096a265a1652165a06586a4a96498649054))).map Grid.toRows)
private def box36647_14_gram665_run24 : Option (Grid 11) := box36647_14_gram665_run24Rows.map Grid.ofRows
private theorem box36647_14_gram665_run24_eq : (box36647_14_gram665_run16.bind (run row36647Orientation.signs 8 0x21a0a0988096a265a1652165a06586a4a96498649054)) = box36647_14_gram665_run24 := by decide +kernel

private def box36647_14_gram665_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram665_run24.bind (run row36647Orientation.signs 3 0x21a0a0988096))).map Grid.toRows)
private def box36647_14_gram665_run32 : Option (Grid 11) := box36647_14_gram665_run32Rows.map Grid.ofRows
private theorem box36647_14_gram665_run32_eq : (box36647_14_gram665_run24.bind (run row36647Orientation.signs 3 0x21a0a0988096)) = box36647_14_gram665_run32 := by decide +kernel

private theorem box36647_14_gram665_run : box36647_14_gram661_right.bind (run row36647Orientation.signs 35 0x21a0a0988096a265a1652165a06586a4a964986490546054a062506264526152605265425061904160414210a46586a461949564916464526152654240614210a46561944061) = box36647_14_gram665_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x21a0a0988096a265a1652165a06586a4a964986490546054a062506264526152605265425061904160414210a46586a461949564916464526152654240614210a46561944061 box36647_14_gram665_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x21a0a0988096a265a1652165a06586a4a964986490546054a062506264526152605265425061904160414210a46586a4619495649164 box36647_14_gram665_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x21a0a0988096a265a1652165a06586a4a964986490546054a062506264526152605265425061 box36647_14_gram665_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x21a0a0988096a265a1652165a06586a4a96498649054 box36647_14_gram665_run24_eq (box36647_14_gram665_run32_eq))))

def box36647_14_gram665 : Tree 11 := .close 35 0x21a0a0988096a265a1652165a06586a4a964986490546054a062506264526152605265425061904160414210a46586a461949564916464526152654240614210a46561944061
private theorem box36647_14_gram665_checked : box36647_14_gram665.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram661_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram665_run (by decide +kernel)

def box36647_14_gram661 : Tree 11 := .split 5 0x60524052425140515041 4 6 (-139024183135517) box36647_14_gram662 box36647_14_gram665
private theorem box36647_14_gram661_checked : box36647_14_gram661.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram660_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram661_run box36647_14_gram661_left_eq box36647_14_gram661_right_eq box36647_14_gram662_checked box36647_14_gram665_checked

private def box36647_14_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram660_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_14_gram666_run0 : Option (Grid 11) := box36647_14_gram666_run0Rows.map Grid.ofRows
private theorem box36647_14_gram666_run0_eq : (box36647_14_gram660_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_14_gram666_run0 := by decide +kernel

private theorem box36647_14_gram666_run : box36647_14_gram660_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_14_gram666_run0 :=
  box36647_14_gram666_run0_eq

def box36647_14_gram666 : Tree 11 := .close 2 0x65424251
private theorem box36647_14_gram666_checked : box36647_14_gram666.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram660_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram666_run (by decide +kernel)

def box36647_14_gram660 : Tree 11 := .split 4 0x6152426521655062 4 5 (15741129565987) box36647_14_gram661 box36647_14_gram666
private theorem box36647_14_gram660_checked : box36647_14_gram660.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram650_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram660_run box36647_14_gram660_left_eq box36647_14_gram660_right_eq box36647_14_gram661_checked box36647_14_gram666_checked

def box36647_14_gram650 : Tree 11 := .split 8 0x61949164615221a66194915461529564 5 6 (126695877778564) box36647_14_gram651 box36647_14_gram660
private theorem box36647_14_gram650_checked : box36647_14_gram650.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram649_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram650_run box36647_14_gram650_left_eq box36647_14_gram650_right_eq box36647_14_gram651_checked box36647_14_gram660_checked

private def box36647_14_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram649_right.bind (run row36647Orientation.signs 8 0x86a1816486a4a461819498649164615221a661949164615221a6a4656194))).map Grid.toRows)
private def box36647_14_gram667_run0 : Option (Grid 11) := box36647_14_gram667_run0Rows.map Grid.ofRows
private theorem box36647_14_gram667_run0_eq : (box36647_14_gram649_right.bind (run row36647Orientation.signs 8 0x86a1816486a4a461819498649164615221a661949164615221a6a4656194)) = box36647_14_gram667_run0 := by decide +kernel

private def box36647_14_gram667_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram667_run0.bind (run row36647Orientation.signs 7 0x86a1816486a4a461819498649164))).map Grid.toRows)
private def box36647_14_gram667_run8 : Option (Grid 11) := box36647_14_gram667_run8Rows.map Grid.ofRows
private theorem box36647_14_gram667_run8_eq : (box36647_14_gram667_run0.bind (run row36647Orientation.signs 7 0x86a1816486a4a461819498649164)) = box36647_14_gram667_run8 := by decide +kernel

private theorem box36647_14_gram667_run : box36647_14_gram649_right.bind (run row36647Orientation.signs 15 0x86a1816486a4a461819498649164615221a661949164615221a6a4656194) = box36647_14_gram667_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x86a1816486a4a461819498649164615221a661949164615221a6a4656194 box36647_14_gram667_run0_eq (box36647_14_gram667_run8_eq)

private def box36647_14_gram667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram667_run8 0 0 5 6 (126695877778564) false).map Grid.toRows)
private def box36647_14_gram667_left : Option (Grid 11) := box36647_14_gram667_leftRows.map Grid.ofRows
private theorem box36647_14_gram667_left_eq : splitChild? row36647Orientation.signs box36647_14_gram667_run8 0 0 5 6 (126695877778564) false = box36647_14_gram667_left := by decide +kernel

private def box36647_14_gram667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram667_run8 0 0 5 6 (126695877778564) true).map Grid.toRows)
private def box36647_14_gram667_right : Option (Grid 11) := box36647_14_gram667_rightRows.map Grid.ofRows
private theorem box36647_14_gram667_right_eq : splitChild? row36647Orientation.signs box36647_14_gram667_run8 0 0 5 6 (126695877778564) true = box36647_14_gram667_right := by decide +kernel

private def box36647_14_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram667_left.bind (run row36647Orientation.signs 8 0x70547083807387927492546250629842604282304210321082a5a2654265856492646452654232a1a381a36180614061316031404310421092a621656194a964a4526452605263815061406160413120421040655062605250616041406563846152605286a150615021a2654265216581646152))).map Grid.toRows)
private def box36647_14_gram668_run0 : Option (Grid 11) := box36647_14_gram668_run0Rows.map Grid.ofRows
private theorem box36647_14_gram668_run0_eq : (box36647_14_gram667_left.bind (run row36647Orientation.signs 8 0x70547083807387927492546250629842604282304210321082a5a2654265856492646452654232a1a381a36180614061316031404310421092a621656194a964a4526452605263815061406160413120421040655062605250616041406563846152605286a150615021a2654265216581646152)) = box36647_14_gram668_run0 := by decide +kernel

private def box36647_14_gram668_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram668_run0.bind (run row36647Orientation.signs 8 0x70547083807387927492546250629842604282304210321082a5a2654265856492646452654232a1a381a36180614061316031404310421092a621656194a964a45264526052638150614061604131204210406550626052506160414065638461526052))).map Grid.toRows)
private def box36647_14_gram668_run8 : Option (Grid 11) := box36647_14_gram668_run8Rows.map Grid.ofRows
private theorem box36647_14_gram668_run8_eq : (box36647_14_gram668_run0.bind (run row36647Orientation.signs 8 0x70547083807387927492546250629842604282304210321082a5a2654265856492646452654232a1a381a36180614061316031404310421092a621656194a964a45264526052638150614061604131204210406550626052506160414065638461526052)) = box36647_14_gram668_run8 := by decide +kernel

private def box36647_14_gram668_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram668_run8.bind (run row36647Orientation.signs 8 0x70547083807387927492546250629842604282304210321082a5a2654265856492646452654232a1a381a36180614061316031404310421092a621656194a964a452645260526381506140616041312042104065))).map Grid.toRows)
private def box36647_14_gram668_run16 : Option (Grid 11) := box36647_14_gram668_run16Rows.map Grid.ofRows
private theorem box36647_14_gram668_run16_eq : (box36647_14_gram668_run8.bind (run row36647Orientation.signs 8 0x70547083807387927492546250629842604282304210321082a5a2654265856492646452654232a1a381a36180614061316031404310421092a621656194a964a452645260526381506140616041312042104065)) = box36647_14_gram668_run16 := by decide +kernel

private def box36647_14_gram668_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram668_run16.bind (run row36647Orientation.signs 8 0x70547083807387927492546250629842604282304210321082a5a2654265856492646452654232a1a381a36180614061316031404310421092a621656194a964a4526452))).map Grid.toRows)
private def box36647_14_gram668_run24 : Option (Grid 11) := box36647_14_gram668_run24Rows.map Grid.ofRows
private theorem box36647_14_gram668_run24_eq : (box36647_14_gram668_run16.bind (run row36647Orientation.signs 8 0x70547083807387927492546250629842604282304210321082a5a2654265856492646452654232a1a381a36180614061316031404310421092a621656194a964a4526452)) = box36647_14_gram668_run24 := by decide +kernel

private def box36647_14_gram668_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram668_run24.bind (run row36647Orientation.signs 8 0x70547083807387927492546250629842604282304210321082a5a2654265856492646452654232a1a381a3618061406131603140))).map Grid.toRows)
private def box36647_14_gram668_run32 : Option (Grid 11) := box36647_14_gram668_run32Rows.map Grid.ofRows
private theorem box36647_14_gram668_run32_eq : (box36647_14_gram668_run24.bind (run row36647Orientation.signs 8 0x70547083807387927492546250629842604282304210321082a5a2654265856492646452654232a1a381a3618061406131603140)) = box36647_14_gram668_run32 := by decide +kernel

private def box36647_14_gram668_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram668_run32.bind (run row36647Orientation.signs 8 0x70547083807387927492546250629842604282304210321082a5a2654265856492646452))).map Grid.toRows)
private def box36647_14_gram668_run40 : Option (Grid 11) := box36647_14_gram668_run40Rows.map Grid.ofRows
private theorem box36647_14_gram668_run40_eq : (box36647_14_gram668_run32.bind (run row36647Orientation.signs 8 0x70547083807387927492546250629842604282304210321082a5a2654265856492646452)) = box36647_14_gram668_run40 := by decide +kernel

private def box36647_14_gram668_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram668_run40.bind (run row36647Orientation.signs 8 0x7054708380738792749254625062984260428230))).map Grid.toRows)
private def box36647_14_gram668_run48 : Option (Grid 11) := box36647_14_gram668_run48Rows.map Grid.ofRows
private theorem box36647_14_gram668_run48_eq : (box36647_14_gram668_run40.bind (run row36647Orientation.signs 8 0x7054708380738792749254625062984260428230)) = box36647_14_gram668_run48 := by decide +kernel

private def box36647_14_gram668_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram668_run48.bind (run row36647Orientation.signs 2 0x70547083))).map Grid.toRows)
private def box36647_14_gram668_run56 : Option (Grid 11) := box36647_14_gram668_run56Rows.map Grid.ofRows
private theorem box36647_14_gram668_run56_eq : (box36647_14_gram668_run48.bind (run row36647Orientation.signs 2 0x70547083)) = box36647_14_gram668_run56 := by decide +kernel

private theorem box36647_14_gram668_run : box36647_14_gram667_left.bind (run row36647Orientation.signs 58 0x70547083807387927492546250629842604282304210321082a5a2654265856492646452654232a1a381a36180614061316031404310421092a621656194a964a4526452605263815061406160413120421040655062605250616041406563846152605286a150615021a2654265216581646152) = box36647_14_gram668_run56 :=
  run_from_eq row36647Orientation.signs 8 50 0x70547083807387927492546250629842604282304210321082a5a2654265856492646452654232a1a381a36180614061316031404310421092a621656194a964a4526452605263815061406160413120421040655062605250616041406563846152605286a150615021a2654265216581646152 box36647_14_gram668_run0_eq (run_from_eq row36647Orientation.signs 8 42 0x70547083807387927492546250629842604282304210321082a5a2654265856492646452654232a1a381a36180614061316031404310421092a621656194a964a45264526052638150614061604131204210406550626052506160414065638461526052 box36647_14_gram668_run8_eq (run_from_eq row36647Orientation.signs 8 34 0x70547083807387927492546250629842604282304210321082a5a2654265856492646452654232a1a381a36180614061316031404310421092a621656194a964a452645260526381506140616041312042104065 box36647_14_gram668_run16_eq (run_from_eq row36647Orientation.signs 8 26 0x70547083807387927492546250629842604282304210321082a5a2654265856492646452654232a1a381a36180614061316031404310421092a621656194a964a4526452 box36647_14_gram668_run24_eq (run_from_eq row36647Orientation.signs 8 18 0x70547083807387927492546250629842604282304210321082a5a2654265856492646452654232a1a381a3618061406131603140 box36647_14_gram668_run32_eq (run_from_eq row36647Orientation.signs 8 10 0x70547083807387927492546250629842604282304210321082a5a2654265856492646452 box36647_14_gram668_run40_eq (run_from_eq row36647Orientation.signs 8 2 0x7054708380738792749254625062984260428230 box36647_14_gram668_run48_eq (box36647_14_gram668_run56_eq)))))))

def box36647_14_gram668 : Tree 11 := .close 58 0x70547083807387927492546250629842604282304210321082a5a2654265856492646452654232a1a381a36180614061316031404310421092a621656194a964a4526452605263815061406160413120421040655062605250616041406563846152605286a150615021a2654265216581646152
private theorem box36647_14_gram668_checked : box36647_14_gram668.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram667_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram668_run (by decide +kernel)

private def box36647_14_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram667_right.bind (run row36647Orientation.signs 8 0x654242104061604140656052506150626152))).map Grid.toRows)
private def box36647_14_gram669_run0 : Option (Grid 11) := box36647_14_gram669_run0Rows.map Grid.ofRows
private theorem box36647_14_gram669_run0_eq : (box36647_14_gram667_right.bind (run row36647Orientation.signs 8 0x654242104061604140656052506150626152)) = box36647_14_gram669_run0 := by decide +kernel

private def box36647_14_gram669_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram669_run0.bind (run row36647Orientation.signs 1 0x6542))).map Grid.toRows)
private def box36647_14_gram669_run8 : Option (Grid 11) := box36647_14_gram669_run8Rows.map Grid.ofRows
private theorem box36647_14_gram669_run8_eq : (box36647_14_gram669_run0.bind (run row36647Orientation.signs 1 0x6542)) = box36647_14_gram669_run8 := by decide +kernel

private theorem box36647_14_gram669_run : box36647_14_gram667_right.bind (run row36647Orientation.signs 9 0x654242104061604140656052506150626152) = box36647_14_gram669_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x654242104061604140656052506150626152 box36647_14_gram669_run0_eq (box36647_14_gram669_run8_eq)

def box36647_14_gram669 : Tree 11 := .close 9 0x654242104061604140656052506150626152
private theorem box36647_14_gram669_checked : box36647_14_gram669.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram667_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram669_run (by decide +kernel)

def box36647_14_gram667 : Tree 11 := .split 15 0x86a1816486a4a461819498649164615221a661949164615221a6a4656194 5 6 (126695877778564) box36647_14_gram668 box36647_14_gram669
private theorem box36647_14_gram667_checked : box36647_14_gram667.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram649_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram667_run box36647_14_gram667_left_eq box36647_14_gram667_right_eq box36647_14_gram668_checked box36647_14_gram669_checked

def box36647_14_gram649 : Tree 11 := .split 3 0x215442659154 4 6 (-126695877778564) box36647_14_gram650 box36647_14_gram667
private theorem box36647_14_gram649_checked : box36647_14_gram649.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram648_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram649_run box36647_14_gram649_left_eq box36647_14_gram649_right_eq box36647_14_gram650_checked box36647_14_gram667_checked

private def box36647_14_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram648_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_14_gram670_run0 : Option (Grid 11) := box36647_14_gram670_run0Rows.map Grid.ofRows
private theorem box36647_14_gram670_run0_eq : (box36647_14_gram648_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_14_gram670_run0 := by decide +kernel

private theorem box36647_14_gram670_run : box36647_14_gram648_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_14_gram670_run0 :=
  box36647_14_gram670_run0_eq

private def box36647_14_gram670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram670_run0 0 0 4 6 (-126695877778564) false).map Grid.toRows)
private def box36647_14_gram670_left : Option (Grid 11) := box36647_14_gram670_leftRows.map Grid.ofRows
private theorem box36647_14_gram670_left_eq : splitChild? row36647Orientation.signs box36647_14_gram670_run0 0 0 4 6 (-126695877778564) false = box36647_14_gram670_left := by decide +kernel

private def box36647_14_gram670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram670_run0 0 0 4 6 (-126695877778564) true).map Grid.toRows)
private def box36647_14_gram670_right : Option (Grid 11) := box36647_14_gram670_rightRows.map Grid.ofRows
private theorem box36647_14_gram670_right_eq : splitChild? row36647Orientation.signs box36647_14_gram670_run0 0 0 4 6 (-126695877778564) true = box36647_14_gram670_right := by decide +kernel

private def box36647_14_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram670_left.bind (run row36647Orientation.signs 8 0x61545462645261526542425121a661949154956464526152425121a66152215442656194915442a69564))).map Grid.toRows)
private def box36647_14_gram671_run0 : Option (Grid 11) := box36647_14_gram671_run0Rows.map Grid.ofRows
private theorem box36647_14_gram671_run0_eq : (box36647_14_gram670_left.bind (run row36647Orientation.signs 8 0x61545462645261526542425121a661949154956464526152425121a66152215442656194915442a69564)) = box36647_14_gram671_run0 := by decide +kernel

private def box36647_14_gram671_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram671_run0.bind (run row36647Orientation.signs 8 0x61545462645261526542425121a6619491549564645261524251))).map Grid.toRows)
private def box36647_14_gram671_run8 : Option (Grid 11) := box36647_14_gram671_run8Rows.map Grid.ofRows
private theorem box36647_14_gram671_run8_eq : (box36647_14_gram671_run0.bind (run row36647Orientation.signs 8 0x61545462645261526542425121a6619491549564645261524251)) = box36647_14_gram671_run8 := by decide +kernel

private def box36647_14_gram671_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram671_run8.bind (run row36647Orientation.signs 5 0x61545462645261526542))).map Grid.toRows)
private def box36647_14_gram671_run16 : Option (Grid 11) := box36647_14_gram671_run16Rows.map Grid.ofRows
private theorem box36647_14_gram671_run16_eq : (box36647_14_gram671_run8.bind (run row36647Orientation.signs 5 0x61545462645261526542)) = box36647_14_gram671_run16 := by decide +kernel

private theorem box36647_14_gram671_run : box36647_14_gram670_left.bind (run row36647Orientation.signs 21 0x61545462645261526542425121a661949154956464526152425121a66152215442656194915442a69564) = box36647_14_gram671_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x61545462645261526542425121a661949154956464526152425121a66152215442656194915442a69564 box36647_14_gram671_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x61545462645261526542425121a6619491549564645261524251 box36647_14_gram671_run8_eq (box36647_14_gram671_run16_eq))

def box36647_14_gram671 : Tree 11 := .close 21 0x61545462645261526542425121a661949154956464526152425121a66152215442656194915442a69564
private theorem box36647_14_gram671_checked : box36647_14_gram671.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram670_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram671_run (by decide +kernel)

private def box36647_14_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram670_right.bind (run row36647Orientation.signs 8 0x6542425121a661949154215442a6a4659564))).map Grid.toRows)
private def box36647_14_gram672_run0 : Option (Grid 11) := box36647_14_gram672_run0Rows.map Grid.ofRows
private theorem box36647_14_gram672_run0_eq : (box36647_14_gram670_right.bind (run row36647Orientation.signs 8 0x6542425121a661949154215442a6a4659564)) = box36647_14_gram672_run0 := by decide +kernel

private def box36647_14_gram672_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram672_run0.bind (run row36647Orientation.signs 1 0x6542))).map Grid.toRows)
private def box36647_14_gram672_run8 : Option (Grid 11) := box36647_14_gram672_run8Rows.map Grid.ofRows
private theorem box36647_14_gram672_run8_eq : (box36647_14_gram672_run0.bind (run row36647Orientation.signs 1 0x6542)) = box36647_14_gram672_run8 := by decide +kernel

private theorem box36647_14_gram672_run : box36647_14_gram670_right.bind (run row36647Orientation.signs 9 0x6542425121a661949154215442a6a4659564) = box36647_14_gram672_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x6542425121a661949154215442a6a4659564 box36647_14_gram672_run0_eq (box36647_14_gram672_run8_eq)

def box36647_14_gram672 : Tree 11 := .close 9 0x6542425121a661949154215442a6a4659564
private theorem box36647_14_gram672_checked : box36647_14_gram672.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram670_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram672_run (by decide +kernel)

def box36647_14_gram670 : Tree 11 := .split 1 0x4251 4 6 (-126695877778564) box36647_14_gram671 box36647_14_gram672
private theorem box36647_14_gram670_checked : box36647_14_gram670.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram648_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram670_run box36647_14_gram670_left_eq box36647_14_gram670_right_eq box36647_14_gram671_checked box36647_14_gram672_checked

def box36647_14_gram648 : Tree 11 := .split 4 0x615242a621a5a265 4 5 (28069434922940) box36647_14_gram649 box36647_14_gram670
theorem box36647_14_gram648_checked : box36647_14_gram648.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram647_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram648_run box36647_14_gram648_left_eq box36647_14_gram648_right_eq box36647_14_gram649_checked box36647_14_gram670_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
