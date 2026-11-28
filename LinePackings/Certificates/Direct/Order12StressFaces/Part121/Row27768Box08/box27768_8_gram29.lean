module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box08.Bounds

/-! # Gram checks for row 27768 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27768_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram1_right.bind (run row27768Orientation.signs 14 0x21303210213032102130321021303210213032102130321021303210))).map Grid.toRows)
private def box27768_8_gram29_run0 : Option (Grid 12) := box27768_8_gram29_run0Rows.map Grid.ofRows
private theorem box27768_8_gram29_run0_eq : (box27768_8_gram1_right.bind (run row27768Orientation.signs 14 0x21303210213032102130321021303210213032102130321021303210)) = box27768_8_gram29_run0 := by decide +kernel

private theorem box27768_8_gram29_run : box27768_8_gram1_right.bind (run row27768Orientation.signs 14 0x21303210213032102130321021303210213032102130321021303210) = box27768_8_gram29_run0 :=
  box27768_8_gram29_run0_eq

private def box27768_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram29_run0 0 0 0 5 (72727922300022) false).map Grid.toRows)
private def box27768_8_gram29_left : Option (Grid 12) := box27768_8_gram29_leftRows.map Grid.ofRows
private theorem box27768_8_gram29_left_eq : splitChild? row27768Orientation.signs box27768_8_gram29_run0 0 0 0 5 (72727922300022) false = box27768_8_gram29_left := by decide +kernel

private def box27768_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram29_run0 0 0 0 5 (72727922300022) true).map Grid.toRows)
private def box27768_8_gram29_right : Option (Grid 12) := box27768_8_gram29_rightRows.map Grid.ofRows
private theorem box27768_8_gram29_right_eq : splitChild? row27768Orientation.signs box27768_8_gram29_run0 0 0 0 5 (72727922300022) true = box27768_8_gram29_right := by decide +kernel

private def box27768_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram29_left.bind (run row27768Orientation.signs 25 0xb0838273a95390536372803287a1a3217321a287715482737532732173207054753240314350732070544351752153215210))).map Grid.toRows)
private def box27768_8_gram30_run0 : Option (Grid 12) := box27768_8_gram30_run0Rows.map Grid.ofRows
private theorem box27768_8_gram30_run0_eq : (box27768_8_gram29_left.bind (run row27768Orientation.signs 25 0xb0838273a95390536372803287a1a3217321a287715482737532732173207054753240314350732070544351752153215210)) = box27768_8_gram30_run0 := by decide +kernel

private theorem box27768_8_gram30_run : box27768_8_gram29_left.bind (run row27768Orientation.signs 25 0xb0838273a95390536372803287a1a3217321a287715482737532732173207054753240314350732070544351752153215210) = box27768_8_gram30_run0 :=
  box27768_8_gram30_run0_eq

private def box27768_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram30_run0 0 0 0 5 (50675121975325) false).map Grid.toRows)
private def box27768_8_gram30_left : Option (Grid 12) := box27768_8_gram30_leftRows.map Grid.ofRows
private theorem box27768_8_gram30_left_eq : splitChild? row27768Orientation.signs box27768_8_gram30_run0 0 0 0 5 (50675121975325) false = box27768_8_gram30_left := by decide +kernel

private def box27768_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram30_run0 0 0 0 5 (50675121975325) true).map Grid.toRows)
private def box27768_8_gram30_right : Option (Grid 12) := box27768_8_gram30_rightRows.map Grid.ofRows
private theorem box27768_8_gram30_right_eq : splitChild? row27768Orientation.signs box27768_8_gram30_run0 0 0 0 5 (50675121975325) true = box27768_8_gram30_right := by decide +kernel

private def box27768_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram30_left.bind (run row27768Orientation.signs 32 0x86b996b898b698a58593a98386736372a952a3526352763287a1a27153418521732196504350925096409540632071549053635260529832753240514031532150214350925095405210))).map Grid.toRows)
private def box27768_8_gram31_run0 : Option (Grid 12) := box27768_8_gram31_run0Rows.map Grid.ofRows
private theorem box27768_8_gram31_run0_eq : (box27768_8_gram30_left.bind (run row27768Orientation.signs 32 0x86b996b898b698a58593a98386736372a952a3526352763287a1a27153418521732196504350925096409540632071549053635260529832753240514031532150214350925095405210)) = box27768_8_gram31_run0 := by decide +kernel

private def box27768_8_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram31_run0.bind (run row27768Orientation.signs 5 0x86b996b898b698a58593))).map Grid.toRows)
private def box27768_8_gram31_run32 : Option (Grid 12) := box27768_8_gram31_run32Rows.map Grid.ofRows
private theorem box27768_8_gram31_run32_eq : (box27768_8_gram31_run0.bind (run row27768Orientation.signs 5 0x86b996b898b698a58593)) = box27768_8_gram31_run32 := by decide +kernel

private theorem box27768_8_gram31_run : box27768_8_gram30_left.bind (run row27768Orientation.signs 37 0x86b996b898b698a58593a98386736372a952a3526352763287a1a27153418521732196504350925096409540632071549053635260529832753240514031532150214350925095405210) = box27768_8_gram31_run32 :=
  run_from_eq row27768Orientation.signs 32 5 0x86b996b898b698a58593a98386736372a952a3526352763287a1a27153418521732196504350925096409540632071549053635260529832753240514031532150214350925095405210 box27768_8_gram31_run0_eq (box27768_8_gram31_run32_eq)

def box27768_8_gram31 : Tree 12 := .close 37 0x86b996b898b698a58593a98386736372a952a3526352763287a1a27153418521732196504350925096409540632071549053635260529832753240514031532150214350925095405210
private theorem box27768_8_gram31_checked : box27768_8_gram31.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram30_left = true :=
  Tree.checkToFrom_close_eq box27768_8_gram31_run (by decide +kernel)

private def box27768_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram30_right.bind (run row27768Orientation.signs 9 0xa95390539540b26490534051423143509540))).map Grid.toRows)
private def box27768_8_gram32_run0 : Option (Grid 12) := box27768_8_gram32_run0Rows.map Grid.ofRows
private theorem box27768_8_gram32_run0_eq : (box27768_8_gram30_right.bind (run row27768Orientation.signs 9 0xa95390539540b26490534051423143509540)) = box27768_8_gram32_run0 := by decide +kernel

private theorem box27768_8_gram32_run : box27768_8_gram30_right.bind (run row27768Orientation.signs 9 0xa95390539540b26490534051423143509540) = box27768_8_gram32_run0 :=
  box27768_8_gram32_run0_eq

private def box27768_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram32_run0 0 0 0 5 (61701522137673) false).map Grid.toRows)
private def box27768_8_gram32_left : Option (Grid 12) := box27768_8_gram32_leftRows.map Grid.ofRows
private theorem box27768_8_gram32_left_eq : splitChild? row27768Orientation.signs box27768_8_gram32_run0 0 0 0 5 (61701522137673) false = box27768_8_gram32_left := by decide +kernel

private def box27768_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram32_run0 0 0 0 5 (61701522137673) true).map Grid.toRows)
private def box27768_8_gram32_right : Option (Grid 12) := box27768_8_gram32_rightRows.map Grid.ofRows
private theorem box27768_8_gram32_right_eq : splitChild? row27768Orientation.signs box27768_8_gram32_run0 0 0 0 5 (61701522137673) true = box27768_8_gram32_right := by decide +kernel

private def box27768_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram32_left.bind (run row27768Orientation.signs 32 0x86b996b898b696b486739832763287a17321b490965063509250521086b9638798a5715485938193a983b0838673827390536072b062a952a352983276327532803287a1a2718271a321732196509250915095402130b495b264715470548193905363526052983275324051423173214350925032509150954053105210))).map Grid.toRows)
private def box27768_8_gram33_run0 : Option (Grid 12) := box27768_8_gram33_run0Rows.map Grid.ofRows
private theorem box27768_8_gram33_run0_eq : (box27768_8_gram32_left.bind (run row27768Orientation.signs 32 0x86b996b898b696b486739832763287a17321b490965063509250521086b9638798a5715485938193a983b0838673827390536072b062a952a352983276327532803287a1a2718271a321732196509250915095402130b495b264715470548193905363526052983275324051423173214350925032509150954053105210)) = box27768_8_gram33_run0 := by decide +kernel

private def box27768_8_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram33_run0.bind (run row27768Orientation.signs 31 0x86b996b898b696b486739832763287a17321b490965063509250521086b9638798a5715485938193a983b0838673827390536072b062a952a35298327632))).map Grid.toRows)
private def box27768_8_gram33_run32 : Option (Grid 12) := box27768_8_gram33_run32Rows.map Grid.ofRows
private theorem box27768_8_gram33_run32_eq : (box27768_8_gram33_run0.bind (run row27768Orientation.signs 31 0x86b996b898b696b486739832763287a17321b490965063509250521086b9638798a5715485938193a983b0838673827390536072b062a952a35298327632)) = box27768_8_gram33_run32 := by decide +kernel

private theorem box27768_8_gram33_run : box27768_8_gram32_left.bind (run row27768Orientation.signs 63 0x86b996b898b696b486739832763287a17321b490965063509250521086b9638798a5715485938193a983b0838673827390536072b062a952a352983276327532803287a1a2718271a321732196509250915095402130b495b264715470548193905363526052983275324051423173214350925032509150954053105210) = box27768_8_gram33_run32 :=
  run_from_eq row27768Orientation.signs 32 31 0x86b996b898b696b486739832763287a17321b490965063509250521086b9638798a5715485938193a983b0838673827390536072b062a952a352983276327532803287a1a2718271a321732196509250915095402130b495b264715470548193905363526052983275324051423173214350925032509150954053105210 box27768_8_gram33_run0_eq (box27768_8_gram33_run32_eq)

def box27768_8_gram33 : Tree 12 := .close 63 0x86b996b898b696b486739832763287a17321b490965063509250521086b9638798a5715485938193a983b0838673827390536072b062a952a352983276327532803287a1a2718271a321732196509250915095402130b495b264715470548193905363526052983275324051423173214350925032509150954053105210
private theorem box27768_8_gram33_checked : box27768_8_gram33.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram32_left = true :=
  Tree.checkToFrom_close_eq box27768_8_gram33_run (by decide +kernel)

private def box27768_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram32_right.bind (run row27768Orientation.signs 32 0xb29898b682b6b29696b4b2948673827392539832763287a182717321b4909650645092509540715481939053b492b06263526052983275324251405192509150954053105210))).map Grid.toRows)
private def box27768_8_gram34_run0 : Option (Grid 12) := box27768_8_gram34_run0Rows.map Grid.ofRows
private theorem box27768_8_gram34_run0_eq : (box27768_8_gram32_right.bind (run row27768Orientation.signs 32 0xb29898b682b6b29696b4b2948673827392539832763287a182717321b4909650645092509540715481939053b492b06263526052983275324251405192509150954053105210)) = box27768_8_gram34_run0 := by decide +kernel

private def box27768_8_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram34_run0.bind (run row27768Orientation.signs 3 0xb29898b682b6))).map Grid.toRows)
private def box27768_8_gram34_run32 : Option (Grid 12) := box27768_8_gram34_run32Rows.map Grid.ofRows
private theorem box27768_8_gram34_run32_eq : (box27768_8_gram34_run0.bind (run row27768Orientation.signs 3 0xb29898b682b6)) = box27768_8_gram34_run32 := by decide +kernel

private theorem box27768_8_gram34_run : box27768_8_gram32_right.bind (run row27768Orientation.signs 35 0xb29898b682b6b29696b4b2948673827392539832763287a182717321b4909650645092509540715481939053b492b06263526052983275324251405192509150954053105210) = box27768_8_gram34_run32 :=
  run_from_eq row27768Orientation.signs 32 3 0xb29898b682b6b29696b4b2948673827392539832763287a182717321b4909650645092509540715481939053b492b06263526052983275324251405192509150954053105210 box27768_8_gram34_run0_eq (box27768_8_gram34_run32_eq)

def box27768_8_gram34 : Tree 12 := .close 35 0xb29898b682b6b29696b4b2948673827392539832763287a182717321b4909650645092509540715481939053b492b06263526052983275324251405192509150954053105210
private theorem box27768_8_gram34_checked : box27768_8_gram34.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box27768_8_gram34_run (by decide +kernel)

def box27768_8_gram32 : Tree 12 := .split 9 0xa95390539540b26490534051423143509540 0 5 (61701522137673) box27768_8_gram33 box27768_8_gram34
private theorem box27768_8_gram32_checked : box27768_8_gram32.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram30_right = true :=
  Tree.checkToFrom_split_eq box27768_8_gram32_run box27768_8_gram32_left_eq box27768_8_gram32_right_eq box27768_8_gram33_checked box27768_8_gram34_checked

def box27768_8_gram30 : Tree 12 := .split 25 0xb0838273a95390536372803287a1a3217321a287715482737532732173207054753240314350732070544351752153215210 0 5 (50675121975325) box27768_8_gram31 box27768_8_gram32
private theorem box27768_8_gram30_checked : box27768_8_gram30.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram29_left = true :=
  Tree.checkToFrom_split_eq box27768_8_gram30_run box27768_8_gram30_left_eq box27768_8_gram30_right_eq box27768_8_gram31_checked box27768_8_gram32_checked

private def box27768_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram29_right.bind (run row27768Orientation.signs 8 0x6372732173a8a321a271a25142515210))).map Grid.toRows)
private def box27768_8_gram35_run0 : Option (Grid 12) := box27768_8_gram35_run0Rows.map Grid.ofRows
private theorem box27768_8_gram35_run0_eq : (box27768_8_gram29_right.bind (run row27768Orientation.signs 8 0x6372732173a8a321a271a25142515210)) = box27768_8_gram35_run0 := by decide +kernel

private theorem box27768_8_gram35_run : box27768_8_gram29_right.bind (run row27768Orientation.signs 8 0x6372732173a8a321a271a25142515210) = box27768_8_gram35_run0 :=
  box27768_8_gram35_run0_eq

private def box27768_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram35_run0 0 0 0 5 (94780722624718) false).map Grid.toRows)
private def box27768_8_gram35_left : Option (Grid 12) := box27768_8_gram35_leftRows.map Grid.ofRows
private theorem box27768_8_gram35_left_eq : splitChild? row27768Orientation.signs box27768_8_gram35_run0 0 0 0 5 (94780722624718) false = box27768_8_gram35_left := by decide +kernel

private def box27768_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram35_run0 0 0 0 5 (94780722624718) true).map Grid.toRows)
private def box27768_8_gram35_right : Option (Grid 12) := box27768_8_gram35_rightRows.map Grid.ofRows
private theorem box27768_8_gram35_right_eq : splitChild? row27768Orientation.signs box27768_8_gram35_run0 0 0 0 5 (94780722624718) true = box27768_8_gram35_right := by decide +kernel

private def box27768_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram35_left.bind (run row27768Orientation.signs 32 0x86b998b686b998b69832965086b998b6915486b998b69253905398329650954086b998b6925390539832803286219650954086b9827392539053983273219650964095407154827392539053753287a1827173219540715490537532732195407154905375327321954071549053615260526042753240514231532143505210))).map Grid.toRows)
private def box27768_8_gram36_run0 : Option (Grid 12) := box27768_8_gram36_run0Rows.map Grid.ofRows
private theorem box27768_8_gram36_run0_eq : (box27768_8_gram35_left.bind (run row27768Orientation.signs 32 0x86b998b686b998b69832965086b998b6915486b998b69253905398329650954086b998b6925390539832803286219650954086b9827392539053983273219650964095407154827392539053753287a1827173219540715490537532732195407154905375327321954071549053615260526042753240514231532143505210)) = box27768_8_gram36_run0 := by decide +kernel

private def box27768_8_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram36_run0.bind (run row27768Orientation.signs 32 0x86b998b686b998b69832965086b998b6915486b998b69253905398329650954086b998b6925390539832803286219650954086b9827392539053983273219650))).map Grid.toRows)
private def box27768_8_gram36_run32 : Option (Grid 12) := box27768_8_gram36_run32Rows.map Grid.ofRows
private theorem box27768_8_gram36_run32_eq : (box27768_8_gram36_run0.bind (run row27768Orientation.signs 32 0x86b998b686b998b69832965086b998b6915486b998b69253905398329650954086b998b6925390539832803286219650954086b9827392539053983273219650)) = box27768_8_gram36_run32 := by decide +kernel

private theorem box27768_8_gram36_run : box27768_8_gram35_left.bind (run row27768Orientation.signs 64 0x86b998b686b998b69832965086b998b6915486b998b69253905398329650954086b998b6925390539832803286219650954086b9827392539053983273219650964095407154827392539053753287a1827173219540715490537532732195407154905375327321954071549053615260526042753240514231532143505210) = box27768_8_gram36_run32 :=
  run_from_eq row27768Orientation.signs 32 32 0x86b998b686b998b69832965086b998b6915486b998b69253905398329650954086b998b6925390539832803286219650954086b9827392539053983273219650964095407154827392539053753287a1827173219540715490537532732195407154905375327321954071549053615260526042753240514231532143505210 box27768_8_gram36_run0_eq (box27768_8_gram36_run32_eq)

private def box27768_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram36_run32 0 0 0 5 (83754322462370) false).map Grid.toRows)
private def box27768_8_gram36_left : Option (Grid 12) := box27768_8_gram36_leftRows.map Grid.ofRows
private theorem box27768_8_gram36_left_eq : splitChild? row27768Orientation.signs box27768_8_gram36_run32 0 0 0 5 (83754322462370) false = box27768_8_gram36_left := by decide +kernel

private def box27768_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram36_run32 0 0 0 5 (83754322462370) true).map Grid.toRows)
private def box27768_8_gram36_right : Option (Grid 12) := box27768_8_gram36_rightRows.map Grid.ofRows
private theorem box27768_8_gram36_right_eq : splitChild? row27768Orientation.signs box27768_8_gram36_run32 0 0 0 5 (83754322462370) true = box27768_8_gram36_right := by decide +kernel

private def box27768_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram36_left.bind (run row27768Orientation.signs 32 0x218661a5a68585938293819386738273986282717321965091506150954086b996b898b6715486739253905363526052764273426342604298327532405142319650645043509250954053105210))).map Grid.toRows)
private def box27768_8_gram37_run0 : Option (Grid 12) := box27768_8_gram37_run0Rows.map Grid.ofRows
private theorem box27768_8_gram37_run0_eq : (box27768_8_gram36_left.bind (run row27768Orientation.signs 32 0x218661a5a68585938293819386738273986282717321965091506150954086b996b898b6715486739253905363526052764273426342604298327532405142319650645043509250954053105210)) = box27768_8_gram37_run0 := by decide +kernel

private def box27768_8_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram37_run0.bind (run row27768Orientation.signs 7 0x218661a5a6858593829381938673))).map Grid.toRows)
private def box27768_8_gram37_run32 : Option (Grid 12) := box27768_8_gram37_run32Rows.map Grid.ofRows
private theorem box27768_8_gram37_run32_eq : (box27768_8_gram37_run0.bind (run row27768Orientation.signs 7 0x218661a5a6858593829381938673)) = box27768_8_gram37_run32 := by decide +kernel

private theorem box27768_8_gram37_run : box27768_8_gram36_left.bind (run row27768Orientation.signs 39 0x218661a5a68585938293819386738273986282717321965091506150954086b996b898b6715486739253905363526052764273426342604298327532405142319650645043509250954053105210) = box27768_8_gram37_run32 :=
  run_from_eq row27768Orientation.signs 32 7 0x218661a5a68585938293819386738273986282717321965091506150954086b996b898b6715486739253905363526052764273426342604298327532405142319650645043509250954053105210 box27768_8_gram37_run0_eq (box27768_8_gram37_run32_eq)

def box27768_8_gram37 : Tree 12 := .close 39 0x218661a5a68585938293819386738273986282717321965091506150954086b996b898b6715486739253905363526052764273426342604298327532405142319650645043509250954053105210
private theorem box27768_8_gram37_checked : box27768_8_gram37.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram36_left = true :=
  Tree.checkToFrom_close_eq box27768_8_gram37_run (by decide +kernel)

private def box27768_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram36_right.bind (run row27768Orientation.signs 32 0x6182617281327681827182616150864086b964b982b996b898b6b296719491548493819386739753925363526052764263426042753284324251405142319650645043509150954053105210))).map Grid.toRows)
private def box27768_8_gram38_run0 : Option (Grid 12) := box27768_8_gram38_run0Rows.map Grid.ofRows
private theorem box27768_8_gram38_run0_eq : (box27768_8_gram36_right.bind (run row27768Orientation.signs 32 0x6182617281327681827182616150864086b964b982b996b898b6b296719491548493819386739753925363526052764263426042753284324251405142319650645043509150954053105210)) = box27768_8_gram38_run0 := by decide +kernel

private def box27768_8_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram38_run0.bind (run row27768Orientation.signs 6 0x618261728132768182718261))).map Grid.toRows)
private def box27768_8_gram38_run32 : Option (Grid 12) := box27768_8_gram38_run32Rows.map Grid.ofRows
private theorem box27768_8_gram38_run32_eq : (box27768_8_gram38_run0.bind (run row27768Orientation.signs 6 0x618261728132768182718261)) = box27768_8_gram38_run32 := by decide +kernel

private theorem box27768_8_gram38_run : box27768_8_gram36_right.bind (run row27768Orientation.signs 38 0x6182617281327681827182616150864086b964b982b996b898b6b296719491548493819386739753925363526052764263426042753284324251405142319650645043509150954053105210) = box27768_8_gram38_run32 :=
  run_from_eq row27768Orientation.signs 32 6 0x6182617281327681827182616150864086b964b982b996b898b6b296719491548493819386739753925363526052764263426042753284324251405142319650645043509150954053105210 box27768_8_gram38_run0_eq (box27768_8_gram38_run32_eq)

def box27768_8_gram38 : Tree 12 := .close 38 0x6182617281327681827182616150864086b964b982b996b898b6b296719491548493819386739753925363526052764263426042753284324251405142319650645043509150954053105210
private theorem box27768_8_gram38_checked : box27768_8_gram38.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram36_right = true :=
  Tree.checkToFrom_close_eq box27768_8_gram38_run (by decide +kernel)

def box27768_8_gram36 : Tree 12 := .split 64 0x86b998b686b998b69832965086b998b6915486b998b69253905398329650954086b998b6925390539832803286219650954086b9827392539053983273219650964095407154827392539053753287a1827173219540715490537532732195407154905375327321954071549053615260526042753240514231532143505210 0 5 (83754322462370) box27768_8_gram37 box27768_8_gram38
private theorem box27768_8_gram36_checked : box27768_8_gram36.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram35_left = true :=
  Tree.checkToFrom_split_eq box27768_8_gram36_run box27768_8_gram36_left_eq box27768_8_gram36_right_eq box27768_8_gram37_checked box27768_8_gram38_checked

private def box27768_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram35_right.bind (run row27768Orientation.signs 15 0x8273905387a1732195407154905360527642604275324251405153105210))).map Grid.toRows)
private def box27768_8_gram39_run0 : Option (Grid 12) := box27768_8_gram39_run0Rows.map Grid.ofRows
private theorem box27768_8_gram39_run0_eq : (box27768_8_gram35_right.bind (run row27768Orientation.signs 15 0x8273905387a1732195407154905360527642604275324251405153105210)) = box27768_8_gram39_run0 := by decide +kernel

private theorem box27768_8_gram39_run : box27768_8_gram35_right.bind (run row27768Orientation.signs 15 0x8273905387a1732195407154905360527642604275324251405153105210) = box27768_8_gram39_run0 :=
  box27768_8_gram39_run0_eq

private def box27768_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram39_run0 0 0 0 5 (105807122787066) false).map Grid.toRows)
private def box27768_8_gram39_left : Option (Grid 12) := box27768_8_gram39_leftRows.map Grid.ofRows
private theorem box27768_8_gram39_left_eq : splitChild? row27768Orientation.signs box27768_8_gram39_run0 0 0 0 5 (105807122787066) false = box27768_8_gram39_left := by decide +kernel

private def box27768_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram39_run0 0 0 0 5 (105807122787066) true).map Grid.toRows)
private def box27768_8_gram39_right : Option (Grid 12) := box27768_8_gram39_rightRows.map Grid.ofRows
private theorem box27768_8_gram39_right_eq : splitChild? row27768Orientation.signs box27768_8_gram39_run0 0 0 0 5 (105807122787066) true = box27768_8_gram39_right := by decide +kernel

private def box27768_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram39_left.bind (run row27768Orientation.signs 32 0x8261613086b963b996b8b39898b68273983287a18671965096409540732070947154975392539053615260527642604275324051423164504350954053105210))).map Grid.toRows)
private def box27768_8_gram40_run0 : Option (Grid 12) := box27768_8_gram40_run0Rows.map Grid.ofRows
private theorem box27768_8_gram40_run0_eq : (box27768_8_gram39_left.bind (run row27768Orientation.signs 32 0x8261613086b963b996b8b39898b68273983287a18671965096409540732070947154975392539053615260527642604275324051423164504350954053105210)) = box27768_8_gram40_run0 := by decide +kernel

private theorem box27768_8_gram40_run : box27768_8_gram39_left.bind (run row27768Orientation.signs 32 0x8261613086b963b996b8b39898b68273983287a18671965096409540732070947154975392539053615260527642604275324051423164504350954053105210) = box27768_8_gram40_run0 :=
  box27768_8_gram40_run0_eq

def box27768_8_gram40 : Tree 12 := .close 32 0x8261613086b963b996b8b39898b68273983287a18671965096409540732070947154975392539053615260527642604275324051423164504350954053105210
private theorem box27768_8_gram40_checked : box27768_8_gram40.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram39_left = true :=
  Tree.checkToFrom_close_eq box27768_8_gram40_run (by decide +kernel)

private def box27768_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram39_right.bind (run row27768Orientation.signs 24 0x653263b996b8b39898b6983282a18671a251762196509640715492539053615260526042753242514051954053105210))).map Grid.toRows)
private def box27768_8_gram41_run0 : Option (Grid 12) := box27768_8_gram41_run0Rows.map Grid.ofRows
private theorem box27768_8_gram41_run0_eq : (box27768_8_gram39_right.bind (run row27768Orientation.signs 24 0x653263b996b8b39898b6983282a18671a251762196509640715492539053615260526042753242514051954053105210)) = box27768_8_gram41_run0 := by decide +kernel

private theorem box27768_8_gram41_run : box27768_8_gram39_right.bind (run row27768Orientation.signs 24 0x653263b996b8b39898b6983282a18671a251762196509640715492539053615260526042753242514051954053105210) = box27768_8_gram41_run0 :=
  box27768_8_gram41_run0_eq

def box27768_8_gram41 : Tree 12 := .close 24 0x653263b996b8b39898b6983282a18671a251762196509640715492539053615260526042753242514051954053105210
private theorem box27768_8_gram41_checked : box27768_8_gram41.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram39_right = true :=
  Tree.checkToFrom_close_eq box27768_8_gram41_run (by decide +kernel)

def box27768_8_gram39 : Tree 12 := .split 15 0x8273905387a1732195407154905360527642604275324251405153105210 0 5 (105807122787066) box27768_8_gram40 box27768_8_gram41
private theorem box27768_8_gram39_checked : box27768_8_gram39.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram35_right = true :=
  Tree.checkToFrom_split_eq box27768_8_gram39_run box27768_8_gram39_left_eq box27768_8_gram39_right_eq box27768_8_gram40_checked box27768_8_gram41_checked

def box27768_8_gram35 : Tree 12 := .split 8 0x6372732173a8a321a271a25142515210 0 5 (94780722624718) box27768_8_gram36 box27768_8_gram39
private theorem box27768_8_gram35_checked : box27768_8_gram35.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram29_right = true :=
  Tree.checkToFrom_split_eq box27768_8_gram35_run box27768_8_gram35_left_eq box27768_8_gram35_right_eq box27768_8_gram36_checked box27768_8_gram39_checked

def box27768_8_gram29 : Tree 12 := .split 14 0x21303210213032102130321021303210213032102130321021303210 0 5 (72727922300022) box27768_8_gram30 box27768_8_gram35
theorem box27768_8_gram29_checked : box27768_8_gram29.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box27768_8_gram29_run box27768_8_gram29_left_eq box27768_8_gram29_right_eq box27768_8_gram30_checked box27768_8_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
