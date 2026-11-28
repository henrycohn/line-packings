module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box03.Bounds

/-! # Gram checks for row 27768 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27768_3_gram1_run : box27768_3_gram0_left.bind (run row27768Orientation.signs 0 0x0) = box27768_3_gram0_left :=
  run_from_zero row27768Orientation.signs 0 box27768_3_gram0_left

private def box27768_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_3_gram0_left 0 0 1 2 (83458715433106) false).map Grid.toRows)
private def box27768_3_gram1_left : Option (Grid 12) := box27768_3_gram1_leftRows.map Grid.ofRows
private theorem box27768_3_gram1_left_eq : splitChild? row27768Orientation.signs box27768_3_gram0_left 0 0 1 2 (83458715433106) false = box27768_3_gram1_left := by decide +kernel

private def box27768_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_3_gram0_left 0 0 1 2 (83458715433106) true).map Grid.toRows)
private def box27768_3_gram1_right : Option (Grid 12) := box27768_3_gram1_rightRows.map Grid.ofRows
private theorem box27768_3_gram1_right_eq : splitChild? row27768Orientation.signs box27768_3_gram0_left 0 0 1 2 (83458715433106) true = box27768_3_gram1_right := by decide +kernel

private def box27768_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram1_left.bind (run row27768Orientation.signs 6 0x73a2a32182a7a27132505210))).map Grid.toRows)
private def box27768_3_gram2_run0 : Option (Grid 12) := box27768_3_gram2_run0Rows.map Grid.ofRows
private theorem box27768_3_gram2_run0_eq : (box27768_3_gram1_left.bind (run row27768Orientation.signs 6 0x73a2a32182a7a27132505210)) = box27768_3_gram2_run0 := by decide +kernel

private theorem box27768_3_gram2_run : box27768_3_gram1_left.bind (run row27768Orientation.signs 6 0x73a2a32182a7a27132505210) = box27768_3_gram2_run0 :=
  box27768_3_gram2_run0_eq

private def box27768_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_3_gram2_run0 0 0 0 5 (67434296973385) false).map Grid.toRows)
private def box27768_3_gram2_left : Option (Grid 12) := box27768_3_gram2_leftRows.map Grid.ofRows
private theorem box27768_3_gram2_left_eq : splitChild? row27768Orientation.signs box27768_3_gram2_run0 0 0 0 5 (67434296973385) false = box27768_3_gram2_left := by decide +kernel

private def box27768_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_3_gram2_run0 0 0 0 5 (67434296973385) true).map Grid.toRows)
private def box27768_3_gram2_right : Option (Grid 12) := box27768_3_gram2_rightRows.map Grid.ofRows
private theorem box27768_3_gram2_right_eq : splitChild? row27768Orientation.signs box27768_3_gram2_run0 0 0 0 5 (67434296973385) true = box27768_3_gram2_right := by decide +kernel

private def box27768_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram2_left.bind (run row27768Orientation.signs 32 0x3276768387637382638263728632763287a18271732186b982b996b8638798a571548193a9838673925385a2a3827382a952a3527632753287a1a2719640954086b982b998a57364b264715485938193a98392539153905363726072a952a3526042983276327532a271827142314031a32173215321965043504250325021509640954091307154705492539053637263526052753240317321532150214350325021509540a953905376424351532150213250215095405210))).map Grid.toRows)
private def box27768_3_gram3_run0 : Option (Grid 12) := box27768_3_gram3_run0Rows.map Grid.ofRows
private theorem box27768_3_gram3_run0_eq : (box27768_3_gram2_left.bind (run row27768Orientation.signs 32 0x3276768387637382638263728632763287a18271732186b982b996b8638798a571548193a9838673925385a2a3827382a952a3527632753287a1a2719640954086b982b998a57364b264715485938193a98392539153905363726072a952a3526042983276327532a271827142314031a32173215321965043504250325021509640954091307154705492539053637263526052753240317321532150214350325021509540a953905376424351532150213250215095405210)) = box27768_3_gram3_run0 := by decide +kernel

private def box27768_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram3_run0.bind (run row27768Orientation.signs 32 0x3276768387637382638263728632763287a18271732186b982b996b8638798a571548193a9838673925385a2a3827382a952a3527632753287a1a2719640954086b982b998a57364b264715485938193a98392539153905363726072a952a3526042983276327532a271827142314031a3217321532196504350))).map Grid.toRows)
private def box27768_3_gram3_run32 : Option (Grid 12) := box27768_3_gram3_run32Rows.map Grid.ofRows
private theorem box27768_3_gram3_run32_eq : (box27768_3_gram3_run0.bind (run row27768Orientation.signs 32 0x3276768387637382638263728632763287a18271732186b982b996b8638798a571548193a9838673925385a2a3827382a952a3527632753287a1a2719640954086b982b998a57364b264715485938193a98392539153905363726072a952a3526042983276327532a271827142314031a3217321532196504350)) = box27768_3_gram3_run32 := by decide +kernel

private def box27768_3_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram3_run32.bind (run row27768Orientation.signs 29 0x3276768387637382638263728632763287a18271732186b982b996b8638798a571548193a9838673925385a2a3827382a952a3527632753287a1))).map Grid.toRows)
private def box27768_3_gram3_run64 : Option (Grid 12) := box27768_3_gram3_run64Rows.map Grid.ofRows
private theorem box27768_3_gram3_run64_eq : (box27768_3_gram3_run32.bind (run row27768Orientation.signs 29 0x3276768387637382638263728632763287a18271732186b982b996b8638798a571548193a9838673925385a2a3827382a952a3527632753287a1)) = box27768_3_gram3_run64 := by decide +kernel

private theorem box27768_3_gram3_run : box27768_3_gram2_left.bind (run row27768Orientation.signs 93 0x3276768387637382638263728632763287a18271732186b982b996b8638798a571548193a9838673925385a2a3827382a952a3527632753287a1a2719640954086b982b998a57364b264715485938193a98392539153905363726072a952a3526042983276327532a271827142314031a32173215321965043504250325021509640954091307154705492539053637263526052753240317321532150214350325021509540a953905376424351532150213250215095405210) = box27768_3_gram3_run64 :=
  run_from_eq row27768Orientation.signs 32 61 0x3276768387637382638263728632763287a18271732186b982b996b8638798a571548193a9838673925385a2a3827382a952a3527632753287a1a2719640954086b982b998a57364b264715485938193a98392539153905363726072a952a3526042983276327532a271827142314031a32173215321965043504250325021509640954091307154705492539053637263526052753240317321532150214350325021509540a953905376424351532150213250215095405210 box27768_3_gram3_run0_eq (run_from_eq row27768Orientation.signs 32 29 0x3276768387637382638263728632763287a18271732186b982b996b8638798a571548193a9838673925385a2a3827382a952a3527632753287a1a2719640954086b982b998a57364b264715485938193a98392539153905363726072a952a3526042983276327532a271827142314031a3217321532196504350 box27768_3_gram3_run32_eq (box27768_3_gram3_run64_eq))

def box27768_3_gram3 : Tree 12 := .close 93 0x3276768387637382638263728632763287a18271732186b982b996b8638798a571548193a9838673925385a2a3827382a952a3527632753287a1a2719640954086b982b998a57364b264715485938193a98392539153905363726072a952a3526042983276327532a271827142314031a32173215321965043504250325021509640954091307154705492539053637263526052753240317321532150214350325021509540a953905376424351532150213250215095405210
private theorem box27768_3_gram3_checked : box27768_3_gram3.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box27768_3_gram3_run (by decide +kernel)

private def box27768_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram2_right.bind (run row27768Orientation.signs 1 0x4350))).map Grid.toRows)
private def box27768_3_gram4_run0 : Option (Grid 12) := box27768_3_gram4_run0Rows.map Grid.ofRows
private theorem box27768_3_gram4_run0_eq : (box27768_3_gram2_right.bind (run row27768Orientation.signs 1 0x4350)) = box27768_3_gram4_run0 := by decide +kernel

private theorem box27768_3_gram4_run : box27768_3_gram2_right.bind (run row27768Orientation.signs 1 0x4350) = box27768_3_gram4_run0 :=
  box27768_3_gram4_run0_eq

private def box27768_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_3_gram4_run0 0 0 1 2 (50143490294874) false).map Grid.toRows)
private def box27768_3_gram4_left : Option (Grid 12) := box27768_3_gram4_leftRows.map Grid.ofRows
private theorem box27768_3_gram4_left_eq : splitChild? row27768Orientation.signs box27768_3_gram4_run0 0 0 1 2 (50143490294874) false = box27768_3_gram4_left := by decide +kernel

private def box27768_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_3_gram4_run0 0 0 1 2 (50143490294874) true).map Grid.toRows)
private def box27768_3_gram4_right : Option (Grid 12) := box27768_3_gram4_rightRows.map Grid.ofRows
private theorem box27768_3_gram4_right_eq : splitChild? row27768Orientation.signs box27768_3_gram4_run0 0 0 1 2 (50143490294874) true = box27768_3_gram4_right := by decide +kernel

private def box27768_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram4_left.bind (run row27768Orientation.signs 25 0x82b686408490983260727081a0218021b264849392539053647276429832843282a1a2714251405153215021925032505210))).map Grid.toRows)
private def box27768_3_gram5_run0 : Option (Grid 12) := box27768_3_gram5_run0Rows.map Grid.ofRows
private theorem box27768_3_gram5_run0_eq : (box27768_3_gram4_left.bind (run row27768Orientation.signs 25 0x82b686408490983260727081a0218021b264849392539053647276429832843282a1a2714251405153215021925032505210)) = box27768_3_gram5_run0 := by decide +kernel

private theorem box27768_3_gram5_run : box27768_3_gram4_left.bind (run row27768Orientation.signs 25 0x82b686408490983260727081a0218021b264849392539053647276429832843282a1a2714251405153215021925032505210) = box27768_3_gram5_run0 :=
  box27768_3_gram5_run0_eq

private def box27768_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_3_gram5_run0 0 0 0 5 (91162714072491) false).map Grid.toRows)
private def box27768_3_gram5_left : Option (Grid 12) := box27768_3_gram5_leftRows.map Grid.ofRows
private theorem box27768_3_gram5_left_eq : splitChild? row27768Orientation.signs box27768_3_gram5_run0 0 0 0 5 (91162714072491) false = box27768_3_gram5_left := by decide +kernel

private def box27768_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_3_gram5_run0 0 0 0 5 (91162714072491) true).map Grid.toRows)
private def box27768_3_gram5_right : Option (Grid 12) := box27768_3_gram5_rightRows.map Grid.ofRows
private theorem box27768_3_gram5_right_eq : splitChild? row27768Orientation.signs box27768_3_gram5_run0 0 0 0 5 (91162714072491) true = box27768_3_gram5_right := by decide +kernel

private def box27768_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram5_left.bind (run row27768Orientation.signs 15 0x82b686a582a5b2858593a65385a26372a352853273215321325021505210))).map Grid.toRows)
private def box27768_3_gram6_run0 : Option (Grid 12) := box27768_3_gram6_run0Rows.map Grid.ofRows
private theorem box27768_3_gram6_run0_eq : (box27768_3_gram5_left.bind (run row27768Orientation.signs 15 0x82b686a582a5b2858593a65385a26372a352853273215321325021505210)) = box27768_3_gram6_run0 := by decide +kernel

private theorem box27768_3_gram6_run : box27768_3_gram5_left.bind (run row27768Orientation.signs 15 0x82b686a582a5b2858593a65385a26372a352853273215321325021505210) = box27768_3_gram6_run0 :=
  box27768_3_gram6_run0_eq

def box27768_3_gram6 : Tree 12 := .close 15 0x82b686a582a5b2858593a65385a26372a352853273215321325021505210
private theorem box27768_3_gram6_checked : box27768_3_gram6.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box27768_3_gram6_run (by decide +kernel)

private def box27768_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram5_right.bind (run row27768Orientation.signs 32 0x82b992b8b29898b682b6b285b593859385a296408640954086b996b898b682b6607298409640864086b996b8708484726072849098409640864082b67084905384726072849098408640954082b67084905384726072849098408640954082b684a570848593905385a26072a490849098408640954082b684a5a09570848593905385a26072a952a490849098408640954082b6a0957084859392539053a9528490984086409540a983925390536052983284324051a3214350925032505310))).map Grid.toRows)
private def box27768_3_gram7_run0 : Option (Grid 12) := box27768_3_gram7_run0Rows.map Grid.ofRows
private theorem box27768_3_gram7_run0_eq : (box27768_3_gram5_right.bind (run row27768Orientation.signs 32 0x82b992b8b29898b682b6b285b593859385a296408640954086b996b898b682b6607298409640864086b996b8708484726072849098409640864082b67084905384726072849098408640954082b67084905384726072849098408640954082b684a570848593905385a26072a490849098408640954082b684a5a09570848593905385a26072a952a490849098408640954082b6a0957084859392539053a9528490984086409540a983925390536052983284324051a3214350925032505310)) = box27768_3_gram7_run0 := by decide +kernel

private def box27768_3_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram7_run0.bind (run row27768Orientation.signs 32 0x82b992b8b29898b682b6b285b593859385a296408640954086b996b898b682b6607298409640864086b996b8708484726072849098409640864082b67084905384726072849098408640954082b67084905384726072849098408640954082b684a570848593905385a26072a490849098408640954082b684a5a09570848593))).map Grid.toRows)
private def box27768_3_gram7_run32 : Option (Grid 12) := box27768_3_gram7_run32Rows.map Grid.ofRows
private theorem box27768_3_gram7_run32_eq : (box27768_3_gram7_run0.bind (run row27768Orientation.signs 32 0x82b992b8b29898b682b6b285b593859385a296408640954086b996b898b682b6607298409640864086b996b8708484726072849098409640864082b67084905384726072849098408640954082b67084905384726072849098408640954082b684a570848593905385a26072a490849098408640954082b684a5a09570848593)) = box27768_3_gram7_run32 := by decide +kernel

private def box27768_3_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram7_run32.bind (run row27768Orientation.signs 32 0x82b992b8b29898b682b6b285b593859385a296408640954086b996b898b682b6607298409640864086b996b8708484726072849098409640864082b670849053))).map Grid.toRows)
private def box27768_3_gram7_run64 : Option (Grid 12) := box27768_3_gram7_run64Rows.map Grid.ofRows
private theorem box27768_3_gram7_run64_eq : (box27768_3_gram7_run32.bind (run row27768Orientation.signs 32 0x82b992b8b29898b682b6b285b593859385a296408640954086b996b898b682b6607298409640864086b996b8708484726072849098409640864082b670849053)) = box27768_3_gram7_run64 := by decide +kernel

private theorem box27768_3_gram7_run : box27768_3_gram5_right.bind (run row27768Orientation.signs 96 0x82b992b8b29898b682b6b285b593859385a296408640954086b996b898b682b6607298409640864086b996b8708484726072849098409640864082b67084905384726072849098408640954082b67084905384726072849098408640954082b684a570848593905385a26072a490849098408640954082b684a5a09570848593905385a26072a952a490849098408640954082b6a0957084859392539053a9528490984086409540a983925390536052983284324051a3214350925032505310) = box27768_3_gram7_run64 :=
  run_from_eq row27768Orientation.signs 32 64 0x82b992b8b29898b682b6b285b593859385a296408640954086b996b898b682b6607298409640864086b996b8708484726072849098409640864082b67084905384726072849098408640954082b67084905384726072849098408640954082b684a570848593905385a26072a490849098408640954082b684a5a09570848593905385a26072a952a490849098408640954082b6a0957084859392539053a9528490984086409540a983925390536052983284324051a3214350925032505310 box27768_3_gram7_run0_eq (run_from_eq row27768Orientation.signs 32 32 0x82b992b8b29898b682b6b285b593859385a296408640954086b996b898b682b6607298409640864086b996b8708484726072849098409640864082b67084905384726072849098408640954082b67084905384726072849098408640954082b684a570848593905385a26072a490849098408640954082b684a5a09570848593 box27768_3_gram7_run32_eq (box27768_3_gram7_run64_eq))

def box27768_3_gram7 : Tree 12 := .close 96 0x82b992b8b29898b682b6b285b593859385a296408640954086b996b898b682b6607298409640864086b996b8708484726072849098409640864082b67084905384726072849098408640954082b67084905384726072849098408640954082b684a570848593905385a26072a490849098408640954082b684a5a09570848593905385a26072a952a490849098408640954082b6a0957084859392539053a9528490984086409540a983925390536052983284324051a3214350925032505310
private theorem box27768_3_gram7_checked : box27768_3_gram7.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box27768_3_gram7_run (by decide +kernel)

def box27768_3_gram5 : Tree 12 := .split 25 0x82b686408490983260727081a0218021b264849392539053647276429832843282a1a2714251405153215021925032505210 0 5 (91162714072491) box27768_3_gram6 box27768_3_gram7
private theorem box27768_3_gram5_checked : box27768_3_gram5.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box27768_3_gram5_run box27768_3_gram5_left_eq box27768_3_gram5_right_eq box27768_3_gram6_checked box27768_3_gram7_checked

private theorem box27768_3_gram8_run : box27768_3_gram4_right.bind (run row27768Orientation.signs 0 0x0) = box27768_3_gram4_right :=
  run_from_zero row27768Orientation.signs 0 box27768_3_gram4_right

private def box27768_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_3_gram4_right 0 0 0 5 (90406185272195) false).map Grid.toRows)
private def box27768_3_gram8_left : Option (Grid 12) := box27768_3_gram8_leftRows.map Grid.ofRows
private theorem box27768_3_gram8_left_eq : splitChild? row27768Orientation.signs box27768_3_gram4_right 0 0 0 5 (90406185272195) false = box27768_3_gram8_left := by decide +kernel

private def box27768_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_3_gram4_right 0 0 0 5 (90406185272195) true).map Grid.toRows)
private def box27768_3_gram8_right : Option (Grid 12) := box27768_3_gram8_rightRows.map Grid.ofRows
private theorem box27768_3_gram8_right_eq : splitChild? row27768Orientation.signs box27768_3_gram4_right 0 0 0 5 (90406185272195) true = box27768_3_gram8_right := by decide +kernel

private def box27768_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram8_left.bind (run row27768Orientation.signs 32 0x81939832803287a17081827181939832803287a1827182b991548193983287a1827192509150954081939053983287a182719540819390539832827192509150954091548493905343509540b26492539053405142313250954053105210))).map Grid.toRows)
private def box27768_3_gram9_run0 : Option (Grid 12) := box27768_3_gram9_run0Rows.map Grid.ofRows
private theorem box27768_3_gram9_run0_eq : (box27768_3_gram8_left.bind (run row27768Orientation.signs 32 0x81939832803287a17081827181939832803287a1827182b991548193983287a1827192509150954081939053983287a182719540819390539832827192509150954091548493905343509540b26492539053405142313250954053105210)) = box27768_3_gram9_run0 := by decide +kernel

private def box27768_3_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram9_run0.bind (run row27768Orientation.signs 15 0x81939832803287a17081827181939832803287a1827182b9915481939832))).map Grid.toRows)
private def box27768_3_gram9_run32 : Option (Grid 12) := box27768_3_gram9_run32Rows.map Grid.ofRows
private theorem box27768_3_gram9_run32_eq : (box27768_3_gram9_run0.bind (run row27768Orientation.signs 15 0x81939832803287a17081827181939832803287a1827182b9915481939832)) = box27768_3_gram9_run32 := by decide +kernel

private theorem box27768_3_gram9_run : box27768_3_gram8_left.bind (run row27768Orientation.signs 47 0x81939832803287a17081827181939832803287a1827182b991548193983287a1827192509150954081939053983287a182719540819390539832827192509150954091548493905343509540b26492539053405142313250954053105210) = box27768_3_gram9_run32 :=
  run_from_eq row27768Orientation.signs 32 15 0x81939832803287a17081827181939832803287a1827182b991548193983287a1827192509150954081939053983287a182719540819390539832827192509150954091548493905343509540b26492539053405142313250954053105210 box27768_3_gram9_run0_eq (box27768_3_gram9_run32_eq)

private def box27768_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_3_gram9_run32 0 0 1 2 (66801102863990) false).map Grid.toRows)
private def box27768_3_gram9_left : Option (Grid 12) := box27768_3_gram9_leftRows.map Grid.ofRows
private theorem box27768_3_gram9_left_eq : splitChild? row27768Orientation.signs box27768_3_gram9_run32 0 0 1 2 (66801102863990) false = box27768_3_gram9_left := by decide +kernel

private def box27768_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_3_gram9_run32 0 0 1 2 (66801102863990) true).map Grid.toRows)
private def box27768_3_gram9_right : Option (Grid 12) := box27768_3_gram9_rightRows.map Grid.ofRows
private theorem box27768_3_gram9_right_eq : splitChild? row27768Orientation.signs box27768_3_gram9_run32 0 0 1 2 (66801102863990) true = box27768_3_gram9_right := by decide +kernel

private def box27768_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram9_left.bind (run row27768Orientation.signs 32 0x864086b996b898b696a5a68585a284726072a9529832a27182718021702184909640864082b9b264715485938193a983925364726072604298327532843280328271425142317321532170218490925052103210))).map Grid.toRows)
private def box27768_3_gram10_run0 : Option (Grid 12) := box27768_3_gram10_run0Rows.map Grid.ofRows
private theorem box27768_3_gram10_run0_eq : (box27768_3_gram9_left.bind (run row27768Orientation.signs 32 0x864086b996b898b696a5a68585a284726072a9529832a27182718021702184909640864082b9b264715485938193a983925364726072604298327532843280328271425142317321532170218490925052103210)) = box27768_3_gram10_run0 := by decide +kernel

private def box27768_3_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram10_run0.bind (run row27768Orientation.signs 10 0x864086b996b898b696a5a68585a284726072a952))).map Grid.toRows)
private def box27768_3_gram10_run32 : Option (Grid 12) := box27768_3_gram10_run32Rows.map Grid.ofRows
private theorem box27768_3_gram10_run32_eq : (box27768_3_gram10_run0.bind (run row27768Orientation.signs 10 0x864086b996b898b696a5a68585a284726072a952)) = box27768_3_gram10_run32 := by decide +kernel

private theorem box27768_3_gram10_run : box27768_3_gram9_left.bind (run row27768Orientation.signs 42 0x864086b996b898b696a5a68585a284726072a9529832a27182718021702184909640864082b9b264715485938193a983925364726072604298327532843280328271425142317321532170218490925052103210) = box27768_3_gram10_run32 :=
  run_from_eq row27768Orientation.signs 32 10 0x864086b996b898b696a5a68585a284726072a9529832a27182718021702184909640864082b9b264715485938193a983925364726072604298327532843280328271425142317321532170218490925052103210 box27768_3_gram10_run0_eq (box27768_3_gram10_run32_eq)

def box27768_3_gram10 : Tree 12 := .close 42 0x864086b996b898b696a5a68585a284726072a9529832a27182718021702184909640864082b9b264715485938193a983925364726072604298327532843280328271425142317321532170218490925052103210
private theorem box27768_3_gram10_checked : box27768_3_gram10.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box27768_3_gram10_run (by decide +kernel)

private def box27768_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram9_right.bind (run row27768Orientation.signs 32 0x84908460984086b996b898b684766084983276328032827163219650864086b996b8618798b6608481936072983276328432803287a1827163217021849096508640954086b982b996b86187715481939253905363726072983275328432803287a18271732170218490965091508640954082b97154819392539053607276426042983275328432803287a1827142514231732153217021849052103210))).map Grid.toRows)
private def box27768_3_gram11_run0 : Option (Grid 12) := box27768_3_gram11_run0Rows.map Grid.ofRows
private theorem box27768_3_gram11_run0_eq : (box27768_3_gram9_right.bind (run row27768Orientation.signs 32 0x84908460984086b996b898b684766084983276328032827163219650864086b996b8618798b6608481936072983276328432803287a1827163217021849096508640954086b982b996b86187715481939253905363726072983275328432803287a18271732170218490965091508640954082b97154819392539053607276426042983275328432803287a1827142514231732153217021849052103210)) = box27768_3_gram11_run0 := by decide +kernel

private def box27768_3_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram11_run0.bind (run row27768Orientation.signs 32 0x84908460984086b996b898b684766084983276328032827163219650864086b996b8618798b6608481936072983276328432803287a1827163217021849096508640954086b982b996b86187715481939253905363726072983275328432))).map Grid.toRows)
private def box27768_3_gram11_run32 : Option (Grid 12) := box27768_3_gram11_run32Rows.map Grid.ofRows
private theorem box27768_3_gram11_run32_eq : (box27768_3_gram11_run0.bind (run row27768Orientation.signs 32 0x84908460984086b996b898b684766084983276328032827163219650864086b996b8618798b6608481936072983276328432803287a1827163217021849096508640954086b982b996b86187715481939253905363726072983275328432)) = box27768_3_gram11_run32 := by decide +kernel

private def box27768_3_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram11_run32.bind (run row27768Orientation.signs 15 0x84908460984086b996b898b6847660849832763280328271632196508640))).map Grid.toRows)
private def box27768_3_gram11_run64 : Option (Grid 12) := box27768_3_gram11_run64Rows.map Grid.ofRows
private theorem box27768_3_gram11_run64_eq : (box27768_3_gram11_run32.bind (run row27768Orientation.signs 15 0x84908460984086b996b898b6847660849832763280328271632196508640)) = box27768_3_gram11_run64 := by decide +kernel

private theorem box27768_3_gram11_run : box27768_3_gram9_right.bind (run row27768Orientation.signs 79 0x84908460984086b996b898b684766084983276328032827163219650864086b996b8618798b6608481936072983276328432803287a1827163217021849096508640954086b982b996b86187715481939253905363726072983275328432803287a18271732170218490965091508640954082b97154819392539053607276426042983275328432803287a1827142514231732153217021849052103210) = box27768_3_gram11_run64 :=
  run_from_eq row27768Orientation.signs 32 47 0x84908460984086b996b898b684766084983276328032827163219650864086b996b8618798b6608481936072983276328432803287a1827163217021849096508640954086b982b996b86187715481939253905363726072983275328432803287a18271732170218490965091508640954082b97154819392539053607276426042983275328432803287a1827142514231732153217021849052103210 box27768_3_gram11_run0_eq (run_from_eq row27768Orientation.signs 32 15 0x84908460984086b996b898b684766084983276328032827163219650864086b996b8618798b6608481936072983276328432803287a1827163217021849096508640954086b982b996b86187715481939253905363726072983275328432 box27768_3_gram11_run32_eq (box27768_3_gram11_run64_eq))

def box27768_3_gram11 : Tree 12 := .close 79 0x84908460984086b996b898b684766084983276328032827163219650864086b996b8618798b6608481936072983276328432803287a1827163217021849096508640954086b982b996b86187715481939253905363726072983275328432803287a18271732170218490965091508640954082b97154819392539053607276426042983275328432803287a1827142514231732153217021849052103210
private theorem box27768_3_gram11_checked : box27768_3_gram11.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box27768_3_gram11_run (by decide +kernel)

def box27768_3_gram9 : Tree 12 := .split 47 0x81939832803287a17081827181939832803287a1827182b991548193983287a1827192509150954081939053983287a182719540819390539832827192509150954091548493905343509540b26492539053405142313250954053105210 1 2 (66801102863990) box27768_3_gram10 box27768_3_gram11
private theorem box27768_3_gram9_checked : box27768_3_gram9.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box27768_3_gram9_run box27768_3_gram9_left_eq box27768_3_gram9_right_eq box27768_3_gram10_checked box27768_3_gram11_checked

private def box27768_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram8_right.bind (run row27768Orientation.signs 5 0x90539540905340515310))).map Grid.toRows)
private def box27768_3_gram12_run0 : Option (Grid 12) := box27768_3_gram12_run0Rows.map Grid.ofRows
private theorem box27768_3_gram12_run0_eq : (box27768_3_gram8_right.bind (run row27768Orientation.signs 5 0x90539540905340515310)) = box27768_3_gram12_run0 := by decide +kernel

private theorem box27768_3_gram12_run : box27768_3_gram8_right.bind (run row27768Orientation.signs 5 0x90539540905340515310) = box27768_3_gram12_run0 :=
  box27768_3_gram12_run0_eq

private def box27768_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_3_gram12_run0 0 0 1 2 (66801102863990) false).map Grid.toRows)
private def box27768_3_gram12_left : Option (Grid 12) := box27768_3_gram12_leftRows.map Grid.ofRows
private theorem box27768_3_gram12_left_eq : splitChild? row27768Orientation.signs box27768_3_gram12_run0 0 0 1 2 (66801102863990) false = box27768_3_gram12_left := by decide +kernel

private def box27768_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_3_gram12_run0 0 0 1 2 (66801102863990) true).map Grid.toRows)
private def box27768_3_gram12_right : Option (Grid 12) := box27768_3_gram12_rightRows.map Grid.ofRows
private theorem box27768_3_gram12_right_eq : splitChild? row27768Orientation.signs box27768_3_gram12_run0 0 0 1 2 (66801102863990) true = box27768_3_gram12_right := by decide +kernel

private def box27768_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram12_left.bind (run row27768Orientation.signs 22 0xa9839053637260729832a321a0217021954092539053a45260527642703282a1a27142517321532152103210))).map Grid.toRows)
private def box27768_3_gram13_run0 : Option (Grid 12) := box27768_3_gram13_run0Rows.map Grid.ofRows
private theorem box27768_3_gram13_run0_eq : (box27768_3_gram12_left.bind (run row27768Orientation.signs 22 0xa9839053637260729832a321a0217021954092539053a45260527642703282a1a27142517321532152103210)) = box27768_3_gram13_run0 := by decide +kernel

private theorem box27768_3_gram13_run : box27768_3_gram12_left.bind (run row27768Orientation.signs 22 0xa9839053637260729832a321a0217021954092539053a45260527642703282a1a27142517321532152103210) = box27768_3_gram13_run0 :=
  box27768_3_gram13_run0_eq

private def box27768_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_3_gram13_run0 0 0 0 5 (101892129421600) false).map Grid.toRows)
private def box27768_3_gram13_left : Option (Grid 12) := box27768_3_gram13_leftRows.map Grid.ofRows
private theorem box27768_3_gram13_left_eq : splitChild? row27768Orientation.signs box27768_3_gram13_run0 0 0 0 5 (101892129421600) false = box27768_3_gram13_left := by decide +kernel

private def box27768_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_3_gram13_run0 0 0 0 5 (101892129421600) true).map Grid.toRows)
private def box27768_3_gram13_right : Option (Grid 12) := box27768_3_gram13_rightRows.map Grid.ofRows
private theorem box27768_3_gram13_right_eq : splitChild? row27768Orientation.signs box27768_3_gram13_run0 0 0 0 5 (101892129421600) true = box27768_3_gram13_right := by decide +kernel

private def box27768_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram13_left.bind (run row27768Orientation.signs 24 0x63b996b8b39898b686a58593983282a1a271a62196509250964095407154905363526152605275324051954053105210))).map Grid.toRows)
private def box27768_3_gram14_run0 : Option (Grid 12) := box27768_3_gram14_run0Rows.map Grid.ofRows
private theorem box27768_3_gram14_run0_eq : (box27768_3_gram13_left.bind (run row27768Orientation.signs 24 0x63b996b8b39898b686a58593983282a1a271a62196509250964095407154905363526152605275324051954053105210)) = box27768_3_gram14_run0 := by decide +kernel

private theorem box27768_3_gram14_run : box27768_3_gram13_left.bind (run row27768Orientation.signs 24 0x63b996b8b39898b686a58593983282a1a271a62196509250964095407154905363526152605275324051954053105210) = box27768_3_gram14_run0 :=
  box27768_3_gram14_run0_eq

def box27768_3_gram14 : Tree 12 := .close 24 0x63b996b8b39898b686a58593983282a1a271a62196509250964095407154905363526152605275324051954053105210
private theorem box27768_3_gram14_checked : box27768_3_gram14.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box27768_3_gram14_run (by decide +kernel)

private def box27768_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram13_right.bind (run row27768Orientation.signs 32 0x409898b6847686a584a585938493905398328032a6217621a4909650645043509250954096b8618782b686a5b264a0548593a653905363526152605298324051762192506150954053105210))).map Grid.toRows)
private def box27768_3_gram15_run0 : Option (Grid 12) := box27768_3_gram15_run0Rows.map Grid.ofRows
private theorem box27768_3_gram15_run0_eq : (box27768_3_gram13_right.bind (run row27768Orientation.signs 32 0x409898b6847686a584a585938493905398328032a6217621a4909650645043509250954096b8618782b686a5b264a0548593a653905363526152605298324051762192506150954053105210)) = box27768_3_gram15_run0 := by decide +kernel

private def box27768_3_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram15_run0.bind (run row27768Orientation.signs 6 0x409898b6847686a584a58593))).map Grid.toRows)
private def box27768_3_gram15_run32 : Option (Grid 12) := box27768_3_gram15_run32Rows.map Grid.ofRows
private theorem box27768_3_gram15_run32_eq : (box27768_3_gram15_run0.bind (run row27768Orientation.signs 6 0x409898b6847686a584a58593)) = box27768_3_gram15_run32 := by decide +kernel

private theorem box27768_3_gram15_run : box27768_3_gram13_right.bind (run row27768Orientation.signs 38 0x409898b6847686a584a585938493905398328032a6217621a4909650645043509250954096b8618782b686a5b264a0548593a653905363526152605298324051762192506150954053105210) = box27768_3_gram15_run32 :=
  run_from_eq row27768Orientation.signs 32 6 0x409898b6847686a584a585938493905398328032a6217621a4909650645043509250954096b8618782b686a5b264a0548593a653905363526152605298324051762192506150954053105210 box27768_3_gram15_run0_eq (box27768_3_gram15_run32_eq)

def box27768_3_gram15 : Tree 12 := .close 38 0x409898b6847686a584a585938493905398328032a6217621a4909650645043509250954096b8618782b686a5b264a0548593a653905363526152605298324051762192506150954053105210
private theorem box27768_3_gram15_checked : box27768_3_gram15.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box27768_3_gram15_run (by decide +kernel)

def box27768_3_gram13 : Tree 12 := .split 22 0xa9839053637260729832a321a0217021954092539053a45260527642703282a1a27142517321532152103210 0 5 (101892129421600) box27768_3_gram14 box27768_3_gram15
private theorem box27768_3_gram13_checked : box27768_3_gram13.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box27768_3_gram13_run box27768_3_gram13_left_eq box27768_3_gram13_right_eq box27768_3_gram14_checked box27768_3_gram15_checked

private def box27768_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram12_right.bind (run row27768Orientation.signs 27 0x826186b996b8618798b682b68671762186b996b8618798b698328671762196509640b264925361526052764260428271425152103210))).map Grid.toRows)
private def box27768_3_gram16_run0 : Option (Grid 12) := box27768_3_gram16_run0Rows.map Grid.ofRows
private theorem box27768_3_gram16_run0_eq : (box27768_3_gram12_right.bind (run row27768Orientation.signs 27 0x826186b996b8618798b682b68671762186b996b8618798b698328671762196509640b264925361526052764260428271425152103210)) = box27768_3_gram16_run0 := by decide +kernel

private theorem box27768_3_gram16_run : box27768_3_gram12_right.bind (run row27768Orientation.signs 27 0x826186b996b8618798b682b68671762186b996b8618798b698328671762196509640b264925361526052764260428271425152103210) = box27768_3_gram16_run0 :=
  box27768_3_gram16_run0_eq

def box27768_3_gram16 : Tree 12 := .close 27 0x826186b996b8618798b682b68671762186b996b8618798b698328671762196509640b264925361526052764260428271425152103210
private theorem box27768_3_gram16_checked : box27768_3_gram16.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box27768_3_gram16_run (by decide +kernel)

def box27768_3_gram12 : Tree 12 := .split 5 0x90539540905340515310 1 2 (66801102863990) box27768_3_gram13 box27768_3_gram16
private theorem box27768_3_gram12_checked : box27768_3_gram12.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box27768_3_gram12_run box27768_3_gram12_left_eq box27768_3_gram12_right_eq box27768_3_gram13_checked box27768_3_gram16_checked

def box27768_3_gram8 : Tree 12 := .split 0 0x0 0 5 (90406185272195) box27768_3_gram9 box27768_3_gram12
private theorem box27768_3_gram8_checked : box27768_3_gram8.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box27768_3_gram8_run box27768_3_gram8_left_eq box27768_3_gram8_right_eq box27768_3_gram9_checked box27768_3_gram12_checked

def box27768_3_gram4 : Tree 12 := .split 1 0x4350 1 2 (50143490294874) box27768_3_gram5 box27768_3_gram8
private theorem box27768_3_gram4_checked : box27768_3_gram4.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box27768_3_gram4_run box27768_3_gram4_left_eq box27768_3_gram4_right_eq box27768_3_gram5_checked box27768_3_gram8_checked

def box27768_3_gram2 : Tree 12 := .split 6 0x73a2a32182a7a27132505210 0 5 (67434296973385) box27768_3_gram3 box27768_3_gram4
private theorem box27768_3_gram2_checked : box27768_3_gram2.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box27768_3_gram2_run box27768_3_gram2_left_eq box27768_3_gram2_right_eq box27768_3_gram3_checked box27768_3_gram4_checked

private def box27768_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram1_right.bind (run row27768Orientation.signs 16 0x8032213032108273732121307320708180328271823132102130321021303210))).map Grid.toRows)
private def box27768_3_gram17_run0 : Option (Grid 12) := box27768_3_gram17_run0Rows.map Grid.ofRows
private theorem box27768_3_gram17_run0_eq : (box27768_3_gram1_right.bind (run row27768Orientation.signs 16 0x8032213032108273732121307320708180328271823132102130321021303210)) = box27768_3_gram17_run0 := by decide +kernel

private theorem box27768_3_gram17_run : box27768_3_gram1_right.bind (run row27768Orientation.signs 16 0x8032213032108273732121307320708180328271823132102130321021303210) = box27768_3_gram17_run0 :=
  box27768_3_gram17_run0_eq

private def box27768_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_3_gram17_run0 0 0 0 5 (67786330623225) false).map Grid.toRows)
private def box27768_3_gram17_left : Option (Grid 12) := box27768_3_gram17_leftRows.map Grid.ofRows
private theorem box27768_3_gram17_left_eq : splitChild? row27768Orientation.signs box27768_3_gram17_run0 0 0 0 5 (67786330623225) false = box27768_3_gram17_left := by decide +kernel

private def box27768_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_3_gram17_run0 0 0 0 5 (67786330623225) true).map Grid.toRows)
private def box27768_3_gram17_right : Option (Grid 12) := box27768_3_gram17_rightRows.map Grid.ofRows
private theorem box27768_3_gram17_right_eq : splitChild? row27768Orientation.signs box27768_3_gram17_run0 0 0 0 5 (67786330623225) true = box27768_3_gram17_right := by decide +kernel

private def box27768_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram17_left.bind (run row27768Orientation.signs 32 0x409898b68476867363727632803287a1732186b982b996b86387864086b996b8983276328432803242314031849043509640864086b982b9b264715484938093827392539053637260726042983275328432803287a14231403173217021965043509640954082b9b264715482739253905360726042983275324031732170214350954071549253905363527642753243514251532195405210))).map Grid.toRows)
private def box27768_3_gram18_run0 : Option (Grid 12) := box27768_3_gram18_run0Rows.map Grid.ofRows
private theorem box27768_3_gram18_run0_eq : (box27768_3_gram17_left.bind (run row27768Orientation.signs 32 0x409898b68476867363727632803287a1732186b982b996b86387864086b996b8983276328432803242314031849043509640864086b982b9b264715484938093827392539053637260726042983275328432803287a14231403173217021965043509640954082b9b264715482739253905360726042983275324031732170214350954071549253905363527642753243514251532195405210)) = box27768_3_gram18_run0 := by decide +kernel

private def box27768_3_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram18_run0.bind (run row27768Orientation.signs 32 0x409898b68476867363727632803287a1732186b982b996b86387864086b996b8983276328432803242314031849043509640864086b982b9b264715484938093827392539053637260726042983275328432803287a142314031))).map Grid.toRows)
private def box27768_3_gram18_run32 : Option (Grid 12) := box27768_3_gram18_run32Rows.map Grid.ofRows
private theorem box27768_3_gram18_run32_eq : (box27768_3_gram18_run0.bind (run row27768Orientation.signs 32 0x409898b68476867363727632803287a1732186b982b996b86387864086b996b8983276328432803242314031849043509640864086b982b9b264715484938093827392539053637260726042983275328432803287a142314031)) = box27768_3_gram18_run32 := by decide +kernel

private def box27768_3_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram18_run32.bind (run row27768Orientation.signs 13 0x409898b68476867363727632803287a1732186b982b996b86387))).map Grid.toRows)
private def box27768_3_gram18_run64 : Option (Grid 12) := box27768_3_gram18_run64Rows.map Grid.ofRows
private theorem box27768_3_gram18_run64_eq : (box27768_3_gram18_run32.bind (run row27768Orientation.signs 13 0x409898b68476867363727632803287a1732186b982b996b86387)) = box27768_3_gram18_run64 := by decide +kernel

private theorem box27768_3_gram18_run : box27768_3_gram17_left.bind (run row27768Orientation.signs 77 0x409898b68476867363727632803287a1732186b982b996b86387864086b996b8983276328432803242314031849043509640864086b982b9b264715484938093827392539053637260726042983275328432803287a14231403173217021965043509640954082b9b264715482739253905360726042983275324031732170214350954071549253905363527642753243514251532195405210) = box27768_3_gram18_run64 :=
  run_from_eq row27768Orientation.signs 32 45 0x409898b68476867363727632803287a1732186b982b996b86387864086b996b8983276328432803242314031849043509640864086b982b9b264715484938093827392539053637260726042983275328432803287a14231403173217021965043509640954082b9b264715482739253905360726042983275324031732170214350954071549253905363527642753243514251532195405210 box27768_3_gram18_run0_eq (run_from_eq row27768Orientation.signs 32 13 0x409898b68476867363727632803287a1732186b982b996b86387864086b996b8983276328432803242314031849043509640864086b982b9b264715484938093827392539053637260726042983275328432803287a142314031 box27768_3_gram18_run32_eq (box27768_3_gram18_run64_eq))

def box27768_3_gram18 : Tree 12 := .close 77 0x409898b68476867363727632803287a1732186b982b996b86387864086b996b8983276328432803242314031849043509640864086b982b9b264715484938093827392539053637260726042983275328432803287a14231403173217021965043509640954082b9b264715482739253905360726042983275324031732170214350954071549253905363527642753243514251532195405210
private theorem box27768_3_gram18_checked : box27768_3_gram18.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box27768_3_gram18_run (by decide +kernel)

private def box27768_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram17_right.bind (run row27768Orientation.signs 8 0x98326320925376424251405153215210))).map Grid.toRows)
private def box27768_3_gram19_run0 : Option (Grid 12) := box27768_3_gram19_run0Rows.map Grid.ofRows
private theorem box27768_3_gram19_run0_eq : (box27768_3_gram17_right.bind (run row27768Orientation.signs 8 0x98326320925376424251405153215210)) = box27768_3_gram19_run0 := by decide +kernel

private theorem box27768_3_gram19_run : box27768_3_gram17_right.bind (run row27768Orientation.signs 8 0x98326320925376424251405153215210) = box27768_3_gram19_run0 :=
  box27768_3_gram19_run0_eq

private def box27768_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_3_gram19_run0 0 0 0 5 (90582202097115) false).map Grid.toRows)
private def box27768_3_gram19_left : Option (Grid 12) := box27768_3_gram19_leftRows.map Grid.ofRows
private theorem box27768_3_gram19_left_eq : splitChild? row27768Orientation.signs box27768_3_gram19_run0 0 0 0 5 (90582202097115) false = box27768_3_gram19_left := by decide +kernel

private def box27768_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_3_gram19_run0 0 0 0 5 (90582202097115) true).map Grid.toRows)
private def box27768_3_gram19_right : Option (Grid 12) := box27768_3_gram19_rightRows.map Grid.ofRows
private theorem box27768_3_gram19_right_eq : splitChild? row27768Orientation.signs box27768_3_gram19_run0 0 0 0 5 (90582202097115) true = box27768_3_gram19_right := by decide +kernel

private def box27768_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram19_left.bind (run row27768Orientation.signs 32 0x76327681732186b963b996b8b39898b67154983275327321965096408640954071548493925390536152605263426042753284324051423153214350954053105210))).map Grid.toRows)
private def box27768_3_gram20_run0 : Option (Grid 12) := box27768_3_gram20_run0Rows.map Grid.ofRows
private theorem box27768_3_gram20_run0_eq : (box27768_3_gram19_left.bind (run row27768Orientation.signs 32 0x76327681732186b963b996b8b39898b67154983275327321965096408640954071548493925390536152605263426042753284324051423153214350954053105210)) = box27768_3_gram20_run0 := by decide +kernel

private def box27768_3_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram20_run0.bind (run row27768Orientation.signs 1 0x7632))).map Grid.toRows)
private def box27768_3_gram20_run32 : Option (Grid 12) := box27768_3_gram20_run32Rows.map Grid.ofRows
private theorem box27768_3_gram20_run32_eq : (box27768_3_gram20_run0.bind (run row27768Orientation.signs 1 0x7632)) = box27768_3_gram20_run32 := by decide +kernel

private theorem box27768_3_gram20_run : box27768_3_gram19_left.bind (run row27768Orientation.signs 33 0x76327681732186b963b996b8b39898b67154983275327321965096408640954071548493925390536152605263426042753284324051423153214350954053105210) = box27768_3_gram20_run32 :=
  run_from_eq row27768Orientation.signs 32 1 0x76327681732186b963b996b8b39898b67154983275327321965096408640954071548493925390536152605263426042753284324051423153214350954053105210 box27768_3_gram20_run0_eq (box27768_3_gram20_run32_eq)

def box27768_3_gram20 : Tree 12 := .close 33 0x76327681732186b963b996b8b39898b67154983275327321965096408640954071548493925390536152605263426042753284324051423153214350954053105210
private theorem box27768_3_gram20_checked : box27768_3_gram20.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box27768_3_gram20_run (by decide +kernel)

private def box27768_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram19_right.bind (run row27768Orientation.signs 19 0x7632768186b963b996b8b39898b6867176219640905361526052634242514051435053105210))).map Grid.toRows)
private def box27768_3_gram21_run0 : Option (Grid 12) := box27768_3_gram21_run0Rows.map Grid.ofRows
private theorem box27768_3_gram21_run0_eq : (box27768_3_gram19_right.bind (run row27768Orientation.signs 19 0x7632768186b963b996b8b39898b6867176219640905361526052634242514051435053105210)) = box27768_3_gram21_run0 := by decide +kernel

private theorem box27768_3_gram21_run : box27768_3_gram19_right.bind (run row27768Orientation.signs 19 0x7632768186b963b996b8b39898b6867176219640905361526052634242514051435053105210) = box27768_3_gram21_run0 :=
  box27768_3_gram21_run0_eq

def box27768_3_gram21 : Tree 12 := .close 19 0x7632768186b963b996b8b39898b6867176219640905361526052634242514051435053105210
private theorem box27768_3_gram21_checked : box27768_3_gram21.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box27768_3_gram21_run (by decide +kernel)

def box27768_3_gram19 : Tree 12 := .split 8 0x98326320925376424251405153215210 0 5 (90582202097115) box27768_3_gram20 box27768_3_gram21
private theorem box27768_3_gram19_checked : box27768_3_gram19.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram17_right = true :=
  Tree.checkToFrom_split_eq box27768_3_gram19_run box27768_3_gram19_left_eq box27768_3_gram19_right_eq box27768_3_gram20_checked box27768_3_gram21_checked

def box27768_3_gram17 : Tree 12 := .split 16 0x8032213032108273732121307320708180328271823132102130321021303210 0 5 (67786330623225) box27768_3_gram18 box27768_3_gram19
private theorem box27768_3_gram17_checked : box27768_3_gram17.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box27768_3_gram17_run box27768_3_gram17_left_eq box27768_3_gram17_right_eq box27768_3_gram18_checked box27768_3_gram19_checked

def box27768_3_gram1 : Tree 12 := .split 0 0x0 1 2 (83458715433106) box27768_3_gram2 box27768_3_gram17
theorem box27768_3_gram1_checked : box27768_3_gram1.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27768_3_gram1_run box27768_3_gram1_left_eq box27768_3_gram1_right_eq box27768_3_gram2_checked box27768_3_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
