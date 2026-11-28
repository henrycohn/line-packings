module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box12.Bounds

/-! # Gram checks for row 27768 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27768_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram20_right.bind (run row27768Orientation.signs 10 0x735473a2a32143507532a271a251405153105210))).map Grid.toRows)
private def box27768_12_gram32_run0 : Option (Grid 12) := box27768_12_gram32_run0Rows.map Grid.ofRows
private theorem box27768_12_gram32_run0_eq : (box27768_12_gram20_right.bind (run row27768Orientation.signs 10 0x735473a2a32143507532a271a251405153105210)) = box27768_12_gram32_run0 := by decide +kernel

private theorem box27768_12_gram32_run : box27768_12_gram20_right.bind (run row27768Orientation.signs 10 0x735473a2a32143507532a271a251405153105210) = box27768_12_gram32_run0 :=
  box27768_12_gram32_run0_eq

private def box27768_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_12_gram32_run0 0 0 1 2 (74739318826375) false).map Grid.toRows)
private def box27768_12_gram32_left : Option (Grid 12) := box27768_12_gram32_leftRows.map Grid.ofRows
private theorem box27768_12_gram32_left_eq : splitChild? row27768Orientation.signs box27768_12_gram32_run0 0 0 1 2 (74739318826375) false = box27768_12_gram32_left := by decide +kernel

private def box27768_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_12_gram32_run0 0 0 1 2 (74739318826375) true).map Grid.toRows)
private def box27768_12_gram32_right : Option (Grid 12) := box27768_12_gram32_rightRows.map Grid.ofRows
private theorem box27768_12_gram32_right_eq : splitChild? row27768Orientation.signs box27768_12_gram32_run0 0 0 1 2 (74739318826375) true = box27768_12_gram32_right := by decide +kernel

private def box27768_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram32_left.bind (run row27768Orientation.signs 13 0x87a1872182a1823080a3a321a021a0546372a032a27173213210))).map Grid.toRows)
private def box27768_12_gram33_run0 : Option (Grid 12) := box27768_12_gram33_run0Rows.map Grid.ofRows
private theorem box27768_12_gram33_run0_eq : (box27768_12_gram32_left.bind (run row27768Orientation.signs 13 0x87a1872182a1823080a3a321a021a0546372a032a27173213210)) = box27768_12_gram33_run0 := by decide +kernel

private theorem box27768_12_gram33_run : box27768_12_gram32_left.bind (run row27768Orientation.signs 13 0x87a1872182a1823080a3a321a021a0546372a032a27173213210) = box27768_12_gram33_run0 :=
  box27768_12_gram33_run0_eq

private def box27768_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_12_gram33_run0 0 0 0 5 (108500462940774) false).map Grid.toRows)
private def box27768_12_gram33_left : Option (Grid 12) := box27768_12_gram33_leftRows.map Grid.ofRows
private theorem box27768_12_gram33_left_eq : splitChild? row27768Orientation.signs box27768_12_gram33_run0 0 0 0 5 (108500462940774) false = box27768_12_gram33_left := by decide +kernel

private def box27768_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_12_gram33_run0 0 0 0 5 (108500462940774) true).map Grid.toRows)
private def box27768_12_gram33_right : Option (Grid 12) := box27768_12_gram33_rightRows.map Grid.ofRows
private theorem box27768_12_gram33_right_eq : splitChild? row27768Orientation.signs box27768_12_gram33_run0 0 0 0 5 (108500462940774) true = box27768_12_gram33_right := by decide +kernel

private def box27768_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram33_left.bind (run row27768Orientation.signs 32 0x8193983282719540915481939053983287a182a1925096409540915481939053983282a192509540915481939053983282a19250954091548193925390539832925095409154905382a1a2719540715490536352753273216350435091509540b264715490536152605276427532405142314350954053105210))).map Grid.toRows)
private def box27768_12_gram34_run0 : Option (Grid 12) := box27768_12_gram34_run0Rows.map Grid.ofRows
private theorem box27768_12_gram34_run0_eq : (box27768_12_gram33_left.bind (run row27768Orientation.signs 32 0x8193983282719540915481939053983287a182a1925096409540915481939053983282a192509540915481939053983282a19250954091548193925390539832925095409154905382a1a2719540715490536352753273216350435091509540b264715490536152605276427532405142314350954053105210)) = box27768_12_gram34_run0 := by decide +kernel

private def box27768_12_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram34_run0.bind (run row27768Orientation.signs 29 0x8193983282719540915481939053983287a182a1925096409540915481939053983282a192509540915481939053983282a19250954091548193))).map Grid.toRows)
private def box27768_12_gram34_run32 : Option (Grid 12) := box27768_12_gram34_run32Rows.map Grid.ofRows
private theorem box27768_12_gram34_run32_eq : (box27768_12_gram34_run0.bind (run row27768Orientation.signs 29 0x8193983282719540915481939053983287a182a1925096409540915481939053983282a192509540915481939053983282a19250954091548193)) = box27768_12_gram34_run32 := by decide +kernel

private theorem box27768_12_gram34_run : box27768_12_gram33_left.bind (run row27768Orientation.signs 61 0x8193983282719540915481939053983287a182a1925096409540915481939053983282a192509540915481939053983282a19250954091548193925390539832925095409154905382a1a2719540715490536352753273216350435091509540b264715490536152605276427532405142314350954053105210) = box27768_12_gram34_run32 :=
  run_from_eq row27768Orientation.signs 32 29 0x8193983282719540915481939053983287a182a1925096409540915481939053983282a192509540915481939053983282a19250954091548193925390539832925095409154905382a1a2719540715490536352753273216350435091509540b264715490536152605276427532405142314350954053105210 box27768_12_gram34_run0_eq (box27768_12_gram34_run32_eq)

private def box27768_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_12_gram34_run32 0 0 1 2 (66714125936055) false).map Grid.toRows)
private def box27768_12_gram34_left : Option (Grid 12) := box27768_12_gram34_leftRows.map Grid.ofRows
private theorem box27768_12_gram34_left_eq : splitChild? row27768Orientation.signs box27768_12_gram34_run32 0 0 1 2 (66714125936055) false = box27768_12_gram34_left := by decide +kernel

private def box27768_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_12_gram34_run32 0 0 1 2 (66714125936055) true).map Grid.toRows)
private def box27768_12_gram34_right : Option (Grid 12) := box27768_12_gram34_rightRows.map Grid.ofRows
private theorem box27768_12_gram34_right_eq : splitChild? row27768Orientation.signs box27768_12_gram34_run32 0 0 1 2 (66714125936055) true = box27768_12_gram34_right := by decide +kernel

private def box27768_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram34_left.bind (run row27768Orientation.signs 32 0x81b2b182b172b132b781b281b3a882b6b176b285ba65b365b265b5938593b193b792b362a35297429832763282a1b781b2818671a2718271a6219540b3a882b6b764b26471548193867392539053b1626352615298327632753287a182a1a27142519231a32173216321532152103210))).map Grid.toRows)
private def box27768_12_gram35_run0 : Option (Grid 12) := box27768_12_gram35_run0Rows.map Grid.ofRows
private theorem box27768_12_gram35_run0_eq : (box27768_12_gram34_left.bind (run row27768Orientation.signs 32 0x81b2b182b172b132b781b281b3a882b6b176b285ba65b365b265b5938593b193b792b362a35297429832763282a1b781b2818671a2718271a6219540b3a882b6b764b26471548193867392539053b1626352615298327632753287a182a1a27142519231a32173216321532152103210)) = box27768_12_gram35_run0 := by decide +kernel

private def box27768_12_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram35_run0.bind (run row27768Orientation.signs 24 0x81b2b182b172b132b781b281b3a882b6b176b285ba65b365b265b5938593b193b792b362a35297429832763282a1b781))).map Grid.toRows)
private def box27768_12_gram35_run32 : Option (Grid 12) := box27768_12_gram35_run32Rows.map Grid.ofRows
private theorem box27768_12_gram35_run32_eq : (box27768_12_gram35_run0.bind (run row27768Orientation.signs 24 0x81b2b182b172b132b781b281b3a882b6b176b285ba65b365b265b5938593b193b792b362a35297429832763282a1b781)) = box27768_12_gram35_run32 := by decide +kernel

private theorem box27768_12_gram35_run : box27768_12_gram34_left.bind (run row27768Orientation.signs 56 0x81b2b182b172b132b781b281b3a882b6b176b285ba65b365b265b5938593b193b792b362a35297429832763282a1b781b2818671a2718271a6219540b3a882b6b764b26471548193867392539053b1626352615298327632753287a182a1a27142519231a32173216321532152103210) = box27768_12_gram35_run32 :=
  run_from_eq row27768Orientation.signs 32 24 0x81b2b182b172b132b781b281b3a882b6b176b285ba65b365b265b5938593b193b792b362a35297429832763282a1b781b2818671a2718271a6219540b3a882b6b764b26471548193867392539053b1626352615298327632753287a182a1a27142519231a32173216321532152103210 box27768_12_gram35_run0_eq (box27768_12_gram35_run32_eq)

def box27768_12_gram35 : Tree 12 := .close 56 0x81b2b182b172b132b781b281b3a882b6b176b285ba65b365b265b5938593b193b792b362a35297429832763282a1b781b2818671a2718271a6219540b3a882b6b764b26471548193867392539053b1626352615298327632753287a182a1a27142519231a32173216321532152103210
private theorem box27768_12_gram35_checked : box27768_12_gram35.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram34_left = true :=
  Tree.checkToFrom_close_eq box27768_12_gram35_run (by decide +kernel)

private def box27768_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram34_right.bind (run row27768Orientation.signs 32 0x82b992b8b29898b682b6b296b28596b4b593859382739253b342983287a18671827176217321b490965064504350954098b682b6b264b064715481938673965392539053b492b0626352615260527342604298327632753287a182a1a271425173215321925052103210))).map Grid.toRows)
private def box27768_12_gram36_run0 : Option (Grid 12) := box27768_12_gram36_run0Rows.map Grid.ofRows
private theorem box27768_12_gram36_run0_eq : (box27768_12_gram34_right.bind (run row27768Orientation.signs 32 0x82b992b8b29898b682b6b296b28596b4b593859382739253b342983287a18671827176217321b490965064504350954098b682b6b264b064715481938673965392539053b492b0626352615260527342604298327632753287a182a1a271425173215321925052103210)) = box27768_12_gram36_run0 := by decide +kernel

private def box27768_12_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram36_run0.bind (run row27768Orientation.signs 21 0x82b992b8b29898b682b6b296b28596b4b593859382739253b342983287a18671827176217321b4909650))).map Grid.toRows)
private def box27768_12_gram36_run32 : Option (Grid 12) := box27768_12_gram36_run32Rows.map Grid.ofRows
private theorem box27768_12_gram36_run32_eq : (box27768_12_gram36_run0.bind (run row27768Orientation.signs 21 0x82b992b8b29898b682b6b296b28596b4b593859382739253b342983287a18671827176217321b4909650)) = box27768_12_gram36_run32 := by decide +kernel

private theorem box27768_12_gram36_run : box27768_12_gram34_right.bind (run row27768Orientation.signs 53 0x82b992b8b29898b682b6b296b28596b4b593859382739253b342983287a18671827176217321b490965064504350954098b682b6b264b064715481938673965392539053b492b0626352615260527342604298327632753287a182a1a271425173215321925052103210) = box27768_12_gram36_run32 :=
  run_from_eq row27768Orientation.signs 32 21 0x82b992b8b29898b682b6b296b28596b4b593859382739253b342983287a18671827176217321b490965064504350954098b682b6b264b064715481938673965392539053b492b0626352615260527342604298327632753287a182a1a271425173215321925052103210 box27768_12_gram36_run0_eq (box27768_12_gram36_run32_eq)

def box27768_12_gram36 : Tree 12 := .close 53 0x82b992b8b29898b682b6b296b28596b4b593859382739253b342983287a18671827176217321b490965064504350954098b682b6b264b064715481938673965392539053b492b0626352615260527342604298327632753287a182a1a271425173215321925052103210
private theorem box27768_12_gram36_checked : box27768_12_gram36.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram34_right = true :=
  Tree.checkToFrom_close_eq box27768_12_gram36_run (by decide +kernel)

def box27768_12_gram34 : Tree 12 := .split 61 0x8193983282719540915481939053983287a182a1925096409540915481939053983282a192509540915481939053983282a19250954091548193925390539832925095409154905382a1a2719540715490536352753273216350435091509540b264715490536152605276427532405142314350954053105210 1 2 (66714125936055) box27768_12_gram35 box27768_12_gram36
private theorem box27768_12_gram34_checked : box27768_12_gram34.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram33_left = true :=
  Tree.checkToFrom_split_eq box27768_12_gram34_run box27768_12_gram34_left_eq box27768_12_gram34_right_eq box27768_12_gram35_checked box27768_12_gram36_checked

private def box27768_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram33_right.bind (run row27768Orientation.signs 6 0x905395407642405191505310))).map Grid.toRows)
private def box27768_12_gram37_run0 : Option (Grid 12) := box27768_12_gram37_run0Rows.map Grid.ofRows
private theorem box27768_12_gram37_run0_eq : (box27768_12_gram33_right.bind (run row27768Orientation.signs 6 0x905395407642405191505310)) = box27768_12_gram37_run0 := by decide +kernel

private theorem box27768_12_gram37_run : box27768_12_gram33_right.bind (run row27768Orientation.signs 6 0x905395407642405191505310) = box27768_12_gram37_run0 :=
  box27768_12_gram37_run0_eq

private def box27768_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_12_gram37_run0 0 0 1 2 (66714125936055) false).map Grid.toRows)
private def box27768_12_gram37_left : Option (Grid 12) := box27768_12_gram37_leftRows.map Grid.ofRows
private theorem box27768_12_gram37_left_eq : splitChild? row27768Orientation.signs box27768_12_gram37_run0 0 0 1 2 (66714125936055) false = box27768_12_gram37_left := by decide +kernel

private def box27768_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_12_gram37_run0 0 0 1 2 (66714125936055) true).map Grid.toRows)
private def box27768_12_gram37_right : Option (Grid 12) := box27768_12_gram37_rightRows.map Grid.ofRows
private theorem box27768_12_gram37_right_eq : splitChild? row27768Orientation.signs box27768_12_gram37_run0 0 0 1 2 (66714125936055) true = box27768_12_gram37_right := by decide +kernel

private def box27768_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram37_left.bind (run row27768Orientation.signs 32 0x826186b996b898b686a58593819398328271a621965086b996b898b6715490539832753287a182a18671a271762173219650964095407154925390536152605275327321532152103210))).map Grid.toRows)
private def box27768_12_gram38_run0 : Option (Grid 12) := box27768_12_gram38_run0Rows.map Grid.ofRows
private theorem box27768_12_gram38_run0_eq : (box27768_12_gram37_left.bind (run row27768Orientation.signs 32 0x826186b996b898b686a58593819398328271a621965086b996b898b6715490539832753287a182a18671a271762173219650964095407154925390536152605275327321532152103210)) = box27768_12_gram38_run0 := by decide +kernel

private def box27768_12_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram38_run0.bind (run row27768Orientation.signs 5 0x826186b996b898b686a5))).map Grid.toRows)
private def box27768_12_gram38_run32 : Option (Grid 12) := box27768_12_gram38_run32Rows.map Grid.ofRows
private theorem box27768_12_gram38_run32_eq : (box27768_12_gram38_run0.bind (run row27768Orientation.signs 5 0x826186b996b898b686a5)) = box27768_12_gram38_run32 := by decide +kernel

private theorem box27768_12_gram38_run : box27768_12_gram37_left.bind (run row27768Orientation.signs 37 0x826186b996b898b686a58593819398328271a621965086b996b898b6715490539832753287a182a18671a271762173219650964095407154925390536152605275327321532152103210) = box27768_12_gram38_run32 :=
  run_from_eq row27768Orientation.signs 32 5 0x826186b996b898b686a58593819398328271a621965086b996b898b6715490539832753287a182a18671a271762173219650964095407154925390536152605275327321532152103210 box27768_12_gram38_run0_eq (box27768_12_gram38_run32_eq)

def box27768_12_gram38 : Tree 12 := .close 37 0x826186b996b898b686a58593819398328271a621965086b996b898b6715490539832753287a182a18671a271762173219650964095407154925390536152605275327321532152103210
private theorem box27768_12_gram38_checked : box27768_12_gram38.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box27768_12_gram38_run (by decide +kernel)

private def box27768_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram37_right.bind (run row27768Orientation.signs 23 0x81628132826186b996b898b68273983282a18671a271762173219650964071549253615260527532732152103210))).map Grid.toRows)
private def box27768_12_gram39_run0 : Option (Grid 12) := box27768_12_gram39_run0Rows.map Grid.ofRows
private theorem box27768_12_gram39_run0_eq : (box27768_12_gram37_right.bind (run row27768Orientation.signs 23 0x81628132826186b996b898b68273983282a18671a271762173219650964071549253615260527532732152103210)) = box27768_12_gram39_run0 := by decide +kernel

private theorem box27768_12_gram39_run : box27768_12_gram37_right.bind (run row27768Orientation.signs 23 0x81628132826186b996b898b68273983282a18671a271762173219650964071549253615260527532732152103210) = box27768_12_gram39_run0 :=
  box27768_12_gram39_run0_eq

def box27768_12_gram39 : Tree 12 := .close 23 0x81628132826186b996b898b68273983282a18671a271762173219650964071549253615260527532732152103210
private theorem box27768_12_gram39_checked : box27768_12_gram39.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box27768_12_gram39_run (by decide +kernel)

def box27768_12_gram37 : Tree 12 := .split 6 0x905395407642405191505310 1 2 (66714125936055) box27768_12_gram38 box27768_12_gram39
private theorem box27768_12_gram37_checked : box27768_12_gram37.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram33_right = true :=
  Tree.checkToFrom_split_eq box27768_12_gram37_run box27768_12_gram37_left_eq box27768_12_gram37_right_eq box27768_12_gram38_checked box27768_12_gram39_checked

def box27768_12_gram33 : Tree 12 := .split 13 0x87a1872182a1823080a3a321a021a0546372a032a27173213210 0 5 (108500462940774) box27768_12_gram34 box27768_12_gram37
private theorem box27768_12_gram33_checked : box27768_12_gram33.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram32_left = true :=
  Tree.checkToFrom_split_eq box27768_12_gram33_run box27768_12_gram33_left_eq box27768_12_gram33_right_eq box27768_12_gram34_checked box27768_12_gram37_checked

private def box27768_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram32_right.bind (run row27768Orientation.signs 4 0x4251632052103210))).map Grid.toRows)
private def box27768_12_gram40_run0 : Option (Grid 12) := box27768_12_gram40_run0Rows.map Grid.ofRows
private theorem box27768_12_gram40_run0_eq : (box27768_12_gram32_right.bind (run row27768Orientation.signs 4 0x4251632052103210)) = box27768_12_gram40_run0 := by decide +kernel

private theorem box27768_12_gram40_run : box27768_12_gram32_right.bind (run row27768Orientation.signs 4 0x4251632052103210) = box27768_12_gram40_run0 :=
  box27768_12_gram40_run0_eq

private def box27768_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_12_gram40_run0 0 0 0 5 (108500462940774) false).map Grid.toRows)
private def box27768_12_gram40_left : Option (Grid 12) := box27768_12_gram40_leftRows.map Grid.ofRows
private theorem box27768_12_gram40_left_eq : splitChild? row27768Orientation.signs box27768_12_gram40_run0 0 0 0 5 (108500462940774) false = box27768_12_gram40_left := by decide +kernel

private def box27768_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_12_gram40_run0 0 0 0 5 (108500462940774) true).map Grid.toRows)
private def box27768_12_gram40_right : Option (Grid 12) := box27768_12_gram40_rightRows.map Grid.ofRows
private theorem box27768_12_gram40_right_eq : splitChild? row27768Orientation.signs box27768_12_gram40_run0 0 0 0 5 (108500462940774) true = box27768_12_gram40_right := by decide +kernel

private def box27768_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram40_left.bind (run row27768Orientation.signs 32 0x63b9b3a8ba65b36596b4b593a653b362a321b49096506450954063b9b296b06596b4b064b593925390536053b243b342a271b49063b9b296b065b064b593b342b490965096409540b496b296b0649053b0629650964095409253905364506350435095406340b264905360526042405142314350954053105210))).map Grid.toRows)
private def box27768_12_gram41_run0 : Option (Grid 12) := box27768_12_gram41_run0Rows.map Grid.ofRows
private theorem box27768_12_gram41_run0_eq : (box27768_12_gram40_left.bind (run row27768Orientation.signs 32 0x63b9b3a8ba65b36596b4b593a653b362a321b49096506450954063b9b296b06596b4b064b593925390536053b243b342a271b49063b9b296b065b064b593b342b490965096409540b496b296b0649053b0629650964095409253905364506350435095406340b264905360526042405142314350954053105210)) = box27768_12_gram41_run0 := by decide +kernel

private def box27768_12_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram41_run0.bind (run row27768Orientation.signs 29 0x63b9b3a8ba65b36596b4b593a653b362a321b49096506450954063b9b296b06596b4b064b593925390536053b243b342a271b49063b9b296b065))).map Grid.toRows)
private def box27768_12_gram41_run32 : Option (Grid 12) := box27768_12_gram41_run32Rows.map Grid.ofRows
private theorem box27768_12_gram41_run32_eq : (box27768_12_gram41_run0.bind (run row27768Orientation.signs 29 0x63b9b3a8ba65b36596b4b593a653b362a321b49096506450954063b9b296b06596b4b064b593925390536053b243b342a271b49063b9b296b065)) = box27768_12_gram41_run32 := by decide +kernel

private theorem box27768_12_gram41_run : box27768_12_gram40_left.bind (run row27768Orientation.signs 61 0x63b9b3a8ba65b36596b4b593a653b362a321b49096506450954063b9b296b06596b4b064b593925390536053b243b342a271b49063b9b296b065b064b593b342b490965096409540b496b296b0649053b0629650964095409253905364506350435095406340b264905360526042405142314350954053105210) = box27768_12_gram41_run32 :=
  run_from_eq row27768Orientation.signs 32 29 0x63b9b3a8ba65b36596b4b593a653b362a321b49096506450954063b9b296b06596b4b064b593925390536053b243b342a271b49063b9b296b065b064b593b342b490965096409540b496b296b0649053b0629650964095409253905364506350435095406340b264905360526042405142314350954053105210 box27768_12_gram41_run0_eq (box27768_12_gram41_run32_eq)

def box27768_12_gram41 : Tree 12 := .close 61 0x63b9b3a8ba65b36596b4b593a653b362a321b49096506450954063b9b296b06596b4b064b593925390536053b243b342a271b49063b9b296b065b064b593b342b490965096409540b496b296b0649053b0629650964095409253905364506350435095406340b264905360526042405142314350954053105210
private theorem box27768_12_gram41_checked : box27768_12_gram41.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram40_left = true :=
  Tree.checkToFrom_close_eq box27768_12_gram41_run (by decide +kernel)

private def box27768_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram40_right.bind (run row27768Orientation.signs 6 0x905395409053405195405310))).map Grid.toRows)
private def box27768_12_gram42_run0 : Option (Grid 12) := box27768_12_gram42_run0Rows.map Grid.ofRows
private theorem box27768_12_gram42_run0_eq : (box27768_12_gram40_right.bind (run row27768Orientation.signs 6 0x905395409053405195405310)) = box27768_12_gram42_run0 := by decide +kernel

private theorem box27768_12_gram42_run : box27768_12_gram40_right.bind (run row27768Orientation.signs 6 0x905395409053405195405310) = box27768_12_gram42_run0 :=
  box27768_12_gram42_run0_eq

private def box27768_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_12_gram42_run0 0 0 1 2 (82764511716694) false).map Grid.toRows)
private def box27768_12_gram42_left : Option (Grid 12) := box27768_12_gram42_leftRows.map Grid.ofRows
private theorem box27768_12_gram42_left_eq : splitChild? row27768Orientation.signs box27768_12_gram42_run0 0 0 1 2 (82764511716694) false = box27768_12_gram42_left := by decide +kernel

private def box27768_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_12_gram42_run0 0 0 1 2 (82764511716694) true).map Grid.toRows)
private def box27768_12_gram42_right : Option (Grid 12) := box27768_12_gram42_rightRows.map Grid.ofRows
private theorem box27768_12_gram42_right_eq : splitChild? row27768Orientation.signs box27768_12_gram42_run0 0 0 1 2 (82764511716694) true = box27768_12_gram42_right := by decide +kernel

private def box27768_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram42_left.bind (run row27768Orientation.signs 32 0x8053856286328532826186b963b996b8b39898b686738273983287a182a1a2717621732163219650964071549253615260526042753242518231732152103210))).map Grid.toRows)
private def box27768_12_gram43_run0 : Option (Grid 12) := box27768_12_gram43_run0Rows.map Grid.ofRows
private theorem box27768_12_gram43_run0_eq : (box27768_12_gram42_left.bind (run row27768Orientation.signs 32 0x8053856286328532826186b963b996b8b39898b686738273983287a182a1a2717621732163219650964071549253615260526042753242518231732152103210)) = box27768_12_gram43_run0 := by decide +kernel

private theorem box27768_12_gram43_run : box27768_12_gram42_left.bind (run row27768Orientation.signs 32 0x8053856286328532826186b963b996b8b39898b686738273983287a182a1a2717621732163219650964071549253615260526042753242518231732152103210) = box27768_12_gram43_run0 :=
  box27768_12_gram43_run0_eq

def box27768_12_gram43 : Tree 12 := .close 32 0x8053856286328532826186b963b996b8b39898b686738273983287a182a1a2717621732163219650964071549253615260526042753242518231732152103210
private theorem box27768_12_gram43_checked : box27768_12_gram43.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram42_left = true :=
  Tree.checkToFrom_close_eq box27768_12_gram43_run (by decide +kernel)

private def box27768_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram42_right.bind (run row27768Orientation.signs 30 0x52b6b593b283b34282618621b49086b998b682b6b496b296b0629832862196509640b264b0839253615260526042803282a1a2514251823152103210))).map Grid.toRows)
private def box27768_12_gram44_run0 : Option (Grid 12) := box27768_12_gram44_run0Rows.map Grid.ofRows
private theorem box27768_12_gram44_run0_eq : (box27768_12_gram42_right.bind (run row27768Orientation.signs 30 0x52b6b593b283b34282618621b49086b998b682b6b496b296b0629832862196509640b264b0839253615260526042803282a1a2514251823152103210)) = box27768_12_gram44_run0 := by decide +kernel

private theorem box27768_12_gram44_run : box27768_12_gram42_right.bind (run row27768Orientation.signs 30 0x52b6b593b283b34282618621b49086b998b682b6b496b296b0629832862196509640b264b0839253615260526042803282a1a2514251823152103210) = box27768_12_gram44_run0 :=
  box27768_12_gram44_run0_eq

def box27768_12_gram44 : Tree 12 := .close 30 0x52b6b593b283b34282618621b49086b998b682b6b496b296b0629832862196509640b264b0839253615260526042803282a1a2514251823152103210
private theorem box27768_12_gram44_checked : box27768_12_gram44.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram42_right = true :=
  Tree.checkToFrom_close_eq box27768_12_gram44_run (by decide +kernel)

def box27768_12_gram42 : Tree 12 := .split 6 0x905395409053405195405310 1 2 (82764511716694) box27768_12_gram43 box27768_12_gram44
private theorem box27768_12_gram42_checked : box27768_12_gram42.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram40_right = true :=
  Tree.checkToFrom_split_eq box27768_12_gram42_run box27768_12_gram42_left_eq box27768_12_gram42_right_eq box27768_12_gram43_checked box27768_12_gram44_checked

def box27768_12_gram40 : Tree 12 := .split 4 0x4251632052103210 0 5 (108500462940774) box27768_12_gram41 box27768_12_gram42
private theorem box27768_12_gram40_checked : box27768_12_gram40.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram32_right = true :=
  Tree.checkToFrom_split_eq box27768_12_gram40_run box27768_12_gram40_left_eq box27768_12_gram40_right_eq box27768_12_gram41_checked box27768_12_gram42_checked

def box27768_12_gram32 : Tree 12 := .split 10 0x735473a2a32143507532a271a251405153105210 1 2 (74739318826375) box27768_12_gram33 box27768_12_gram40
theorem box27768_12_gram32_checked : box27768_12_gram32.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram20_right = true :=
  Tree.checkToFrom_split_eq box27768_12_gram32_run box27768_12_gram32_left_eq box27768_12_gram32_right_eq box27768_12_gram33_checked box27768_12_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
