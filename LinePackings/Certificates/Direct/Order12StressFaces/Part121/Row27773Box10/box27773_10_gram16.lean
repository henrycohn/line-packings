module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box10.Bounds

/-! # Gram checks for row 27773 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27773_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram6_right.bind (run row27773Orientation.signs 3 0x637276423210))).map Grid.toRows)
private def box27773_10_gram16_run0 : Option (Grid 12) := box27773_10_gram16_run0Rows.map Grid.ofRows
private theorem box27773_10_gram16_run0_eq : (box27773_10_gram6_right.bind (run row27773Orientation.signs 3 0x637276423210)) = box27773_10_gram16_run0 := by decide +kernel

private theorem box27773_10_gram16_run : box27773_10_gram6_right.bind (run row27773Orientation.signs 3 0x637276423210) = box27773_10_gram16_run0 :=
  box27773_10_gram16_run0_eq

private def box27773_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram16_run0 0 0 0 5 (95818242043254) false).map Grid.toRows)
private def box27773_10_gram16_left : Option (Grid 12) := box27773_10_gram16_leftRows.map Grid.ofRows
private theorem box27773_10_gram16_left_eq : splitChild? row27773Orientation.signs box27773_10_gram16_run0 0 0 0 5 (95818242043254) false = box27773_10_gram16_left := by decide +kernel

private def box27773_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram16_run0 0 0 0 5 (95818242043254) true).map Grid.toRows)
private def box27773_10_gram16_right : Option (Grid 12) := box27773_10_gram16_rightRows.map Grid.ofRows
private theorem box27773_10_gram16_right_eq : splitChild? row27773Orientation.signs box27773_10_gram16_run0 0 0 0 5 (95818242043254) true = box27773_10_gram16_right := by decide +kernel

private def box27773_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram16_left.bind (run row27773Orientation.signs 2 0x70324051))).map Grid.toRows)
private def box27773_10_gram17_run0 : Option (Grid 12) := box27773_10_gram17_run0Rows.map Grid.ofRows
private theorem box27773_10_gram17_run0_eq : (box27773_10_gram16_left.bind (run row27773Orientation.signs 2 0x70324051)) = box27773_10_gram17_run0 := by decide +kernel

private theorem box27773_10_gram17_run : box27773_10_gram16_left.bind (run row27773Orientation.signs 2 0x70324051) = box27773_10_gram17_run0 :=
  box27773_10_gram17_run0_eq

private def box27773_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram17_run0 0 0 1 2 (72964231686107) false).map Grid.toRows)
private def box27773_10_gram17_left : Option (Grid 12) := box27773_10_gram17_leftRows.map Grid.ofRows
private theorem box27773_10_gram17_left_eq : splitChild? row27773Orientation.signs box27773_10_gram17_run0 0 0 1 2 (72964231686107) false = box27773_10_gram17_left := by decide +kernel

private def box27773_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram17_run0 0 0 1 2 (72964231686107) true).map Grid.toRows)
private def box27773_10_gram17_right : Option (Grid 12) := box27773_10_gram17_rightRows.map Grid.ofRows
private theorem box27773_10_gram17_right_eq : splitChild? row27773Orientation.signs box27773_10_gram17_run0 0 0 1 2 (72964231686107) true = box27773_10_gram17_right := by decide +kernel

private def box27773_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram17_left.bind (run row27773Orientation.signs 28 0xa06590537632a475a08392536072a781a2818271a32170219540a265b264715463726352604275328032a281827142517321532152103210))).map Grid.toRows)
private def box27773_10_gram18_run0 : Option (Grid 12) := box27773_10_gram18_run0Rows.map Grid.ofRows
private theorem box27773_10_gram18_run0_eq : (box27773_10_gram17_left.bind (run row27773Orientation.signs 28 0xa06590537632a475a08392536072a781a2818271a32170219540a265b264715463726352604275328032a281827142517321532152103210)) = box27773_10_gram18_run0 := by decide +kernel

private theorem box27773_10_gram18_run : box27773_10_gram17_left.bind (run row27773Orientation.signs 28 0xa06590537632a475a08392536072a781a2818271a32170219540a265b264715463726352604275328032a281827142517321532152103210) = box27773_10_gram18_run0 :=
  box27773_10_gram18_run0_eq

private def box27773_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram18_run0 0 0 0 5 (84614898436102) false).map Grid.toRows)
private def box27773_10_gram18_left : Option (Grid 12) := box27773_10_gram18_leftRows.map Grid.ofRows
private theorem box27773_10_gram18_left_eq : splitChild? row27773Orientation.signs box27773_10_gram18_run0 0 0 0 5 (84614898436102) false = box27773_10_gram18_left := by decide +kernel

private def box27773_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram18_run0 0 0 0 5 (84614898436102) true).map Grid.toRows)
private def box27773_10_gram18_right : Option (Grid 12) := box27773_10_gram18_rightRows.map Grid.ofRows
private theorem box27773_10_gram18_right_eq : splitChild? row27773Orientation.signs box27773_10_gram18_run0 0 0 0 5 (84614898436102) true = box27773_10_gram18_right := by decide +kernel

private def box27773_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram18_left.bind (run row27773Orientation.signs 32 0xa065a6b460b4b0a4b064a0836072a352a4b0b490a650a450a640a210a0b9a065b0647054a0839053b0436072b362a952a3527532a28182717321b4904350a64095407520b2a5a265b06471547054b593a08392539053b49264726372b362b062a3526352605275324051423173215321a45043509250325095405210))).map Grid.toRows)
private def box27773_10_gram19_run0 : Option (Grid 12) := box27773_10_gram19_run0Rows.map Grid.ofRows
private theorem box27773_10_gram19_run0_eq : (box27773_10_gram18_left.bind (run row27773Orientation.signs 32 0xa065a6b460b4b0a4b064a0836072a352a4b0b490a650a450a640a210a0b9a065b0647054a0839053b0436072b362a952a3527532a28182717321b4904350a64095407520b2a5a265b06471547054b593a08392539053b49264726372b362b062a3526352605275324051423173215321a45043509250325095405210)) = box27773_10_gram19_run0 := by decide +kernel

private def box27773_10_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram19_run0.bind (run row27773Orientation.signs 30 0xa065a6b460b4b0a4b064a0836072a352a4b0b490a650a450a640a210a0b9a065b0647054a0839053b0436072b362a952a3527532a28182717321b490))).map Grid.toRows)
private def box27773_10_gram19_run32 : Option (Grid 12) := box27773_10_gram19_run32Rows.map Grid.ofRows
private theorem box27773_10_gram19_run32_eq : (box27773_10_gram19_run0.bind (run row27773Orientation.signs 30 0xa065a6b460b4b0a4b064a0836072a352a4b0b490a650a450a640a210a0b9a065b0647054a0839053b0436072b362a952a3527532a28182717321b490)) = box27773_10_gram19_run32 := by decide +kernel

private theorem box27773_10_gram19_run : box27773_10_gram18_left.bind (run row27773Orientation.signs 62 0xa065a6b460b4b0a4b064a0836072a352a4b0b490a650a450a640a210a0b9a065b0647054a0839053b0436072b362a952a3527532a28182717321b4904350a64095407520b2a5a265b06471547054b593a08392539053b49264726372b362b062a3526352605275324051423173215321a45043509250325095405210) = box27773_10_gram19_run32 :=
  run_from_eq row27773Orientation.signs 32 30 0xa065a6b460b4b0a4b064a0836072a352a4b0b490a650a450a640a210a0b9a065b0647054a0839053b0436072b362a952a3527532a28182717321b4904350a64095407520b2a5a265b06471547054b593a08392539053b49264726372b362b062a3526352605275324051423173215321a45043509250325095405210 box27773_10_gram19_run0_eq (box27773_10_gram19_run32_eq)

def box27773_10_gram19 : Tree 12 := .close 62 0xa065a6b460b4b0a4b064a0836072a352a4b0b490a650a450a640a210a0b9a065b0647054a0839053b0436072b362a952a3527532a28182717321b4904350a64095407520b2a5a265b06471547054b593a08392539053b49264726372b362b062a3526352605275324051423173215321a45043509250325095405210
private theorem box27773_10_gram19_checked : box27773_10_gram19.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box27773_10_gram19_run (by decide +kernel)

private def box27773_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram18_right.bind (run row27773Orientation.signs 16 0xb4909053b0629540b264b0649053b4926052a671405142314350925061509540))).map Grid.toRows)
private def box27773_10_gram20_run0 : Option (Grid 12) := box27773_10_gram20_run0Rows.map Grid.ofRows
private theorem box27773_10_gram20_run0_eq : (box27773_10_gram18_right.bind (run row27773Orientation.signs 16 0xb4909053b0629540b264b0649053b4926052a671405142314350925061509540)) = box27773_10_gram20_run0 := by decide +kernel

private theorem box27773_10_gram20_run : box27773_10_gram18_right.bind (run row27773Orientation.signs 16 0xb4909053b0629540b264b0649053b4926052a671405142314350925061509540) = box27773_10_gram20_run0 :=
  box27773_10_gram20_run0_eq

private def box27773_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram20_run0 0 0 1 2 (64871146215797) false).map Grid.toRows)
private def box27773_10_gram20_left : Option (Grid 12) := box27773_10_gram20_leftRows.map Grid.ofRows
private theorem box27773_10_gram20_left_eq : splitChild? row27773Orientation.signs box27773_10_gram20_run0 0 0 1 2 (64871146215797) false = box27773_10_gram20_left := by decide +kernel

private def box27773_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram20_run0 0 0 1 2 (64871146215797) true).map Grid.toRows)
private def box27773_10_gram20_right : Option (Grid 12) := box27773_10_gram20_rightRows.map Grid.ofRows
private theorem box27773_10_gram20_right_eq : splitChild? row27773Orientation.signs box27773_10_gram20_run0 0 0 1 2 (64871146215797) true = box27773_10_gram20_right := by decide +kernel

private def box27773_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram20_left.bind (run row27773Orientation.signs 32 0x428784b682b642b6b4868476b276b8a586a5b2a5b764b593a2838672b362a35276328532a2718271b490a6409540a2b6b2a5a475a265b0647154b593647263726072b3626352604276327532a28182714251a62173215321a0217021612052103210))).map Grid.toRows)
private def box27773_10_gram21_run0 : Option (Grid 12) := box27773_10_gram21_run0Rows.map Grid.ofRows
private theorem box27773_10_gram21_run0_eq : (box27773_10_gram20_left.bind (run row27773Orientation.signs 32 0x428784b682b642b6b4868476b276b8a586a5b2a5b764b593a2838672b362a35276328532a2718271b490a6409540a2b6b2a5a475a265b0647154b593647263726072b3626352604276327532a28182714251a62173215321a0217021612052103210)) = box27773_10_gram21_run0 := by decide +kernel

private def box27773_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram21_run0.bind (run row27773Orientation.signs 17 0x428784b682b642b6b4868476b276b8a586a5b2a5b764b593a2838672b362a3527632))).map Grid.toRows)
private def box27773_10_gram21_run32 : Option (Grid 12) := box27773_10_gram21_run32Rows.map Grid.ofRows
private theorem box27773_10_gram21_run32_eq : (box27773_10_gram21_run0.bind (run row27773Orientation.signs 17 0x428784b682b642b6b4868476b276b8a586a5b2a5b764b593a2838672b362a3527632)) = box27773_10_gram21_run32 := by decide +kernel

private theorem box27773_10_gram21_run : box27773_10_gram20_left.bind (run row27773Orientation.signs 49 0x428784b682b642b6b4868476b276b8a586a5b2a5b764b593a2838672b362a35276328532a2718271b490a6409540a2b6b2a5a475a265b0647154b593647263726072b3626352604276327532a28182714251a62173215321a0217021612052103210) = box27773_10_gram21_run32 :=
  run_from_eq row27773Orientation.signs 32 17 0x428784b682b642b6b4868476b276b8a586a5b2a5b764b593a2838672b362a35276328532a2718271b490a6409540a2b6b2a5a475a265b0647154b593647263726072b3626352604276327532a28182714251a62173215321a0217021612052103210 box27773_10_gram21_run0_eq (box27773_10_gram21_run32_eq)

def box27773_10_gram21 : Tree 12 := .close 49 0x428784b682b642b6b4868476b276b8a586a5b2a5b764b593a2838672b362a35276328532a2718271b490a6409540a2b6b2a5a475a265b0647154b593647263726072b3626352604276327532a28182714251a62173215321a0217021612052103210
private theorem box27773_10_gram21_checked : box27773_10_gram21.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box27773_10_gram21_run (by decide +kernel)

private def box27773_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram20_right.bind (run row27773Orientation.signs 32 0xb0a4b064a0836472b062a452a352a0526052a28182714251b49052b6b2a5a475b265a265b065b0647154b59390536472b36263526052b34260427532a2814251a6217321532152103210))).map Grid.toRows)
private def box27773_10_gram22_run0 : Option (Grid 12) := box27773_10_gram22_run0Rows.map Grid.ofRows
private theorem box27773_10_gram22_run0_eq : (box27773_10_gram20_right.bind (run row27773Orientation.signs 32 0xb0a4b064a0836472b062a452a352a0526052a28182714251b49052b6b2a5a475b265a265b065b0647154b59390536472b36263526052b34260427532a2814251a6217321532152103210)) = box27773_10_gram22_run0 := by decide +kernel

private def box27773_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram22_run0.bind (run row27773Orientation.signs 5 0xb0a4b064a0836472b062))).map Grid.toRows)
private def box27773_10_gram22_run32 : Option (Grid 12) := box27773_10_gram22_run32Rows.map Grid.ofRows
private theorem box27773_10_gram22_run32_eq : (box27773_10_gram22_run0.bind (run row27773Orientation.signs 5 0xb0a4b064a0836472b062)) = box27773_10_gram22_run32 := by decide +kernel

private theorem box27773_10_gram22_run : box27773_10_gram20_right.bind (run row27773Orientation.signs 37 0xb0a4b064a0836472b062a452a352a0526052a28182714251b49052b6b2a5a475b265a265b065b0647154b59390536472b36263526052b34260427532a2814251a6217321532152103210) = box27773_10_gram22_run32 :=
  run_from_eq row27773Orientation.signs 32 5 0xb0a4b064a0836472b062a452a352a0526052a28182714251b49052b6b2a5a475b265a265b065b0647154b59390536472b36263526052b34260427532a2814251a6217321532152103210 box27773_10_gram22_run0_eq (box27773_10_gram22_run32_eq)

def box27773_10_gram22 : Tree 12 := .close 37 0xb0a4b064a0836472b062a452a352a0526052a28182714251b49052b6b2a5a475b265a265b065b0647154b59390536472b36263526052b34260427532a2814251a6217321532152103210
private theorem box27773_10_gram22_checked : box27773_10_gram22.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram20_right = true :=
  Tree.checkToFrom_close_eq box27773_10_gram22_run (by decide +kernel)

def box27773_10_gram20 : Tree 12 := .split 16 0xb4909053b0629540b264b0649053b4926052a671405142314350925061509540 1 2 (64871146215797) box27773_10_gram21 box27773_10_gram22
private theorem box27773_10_gram20_checked : box27773_10_gram20.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram18_right = true :=
  Tree.checkToFrom_split_eq box27773_10_gram20_run box27773_10_gram20_left_eq box27773_10_gram20_right_eq box27773_10_gram21_checked box27773_10_gram22_checked

def box27773_10_gram18 : Tree 12 := .split 28 0xa06590537632a475a08392536072a781a2818271a32170219540a265b264715463726352604275328032a281827142517321532152103210 0 5 (84614898436102) box27773_10_gram19 box27773_10_gram20
private theorem box27773_10_gram18_checked : box27773_10_gram18.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box27773_10_gram18_run box27773_10_gram18_left_eq box27773_10_gram18_right_eq box27773_10_gram19_checked box27773_10_gram20_checked

private def box27773_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram17_right.bind (run row27773Orientation.signs 12 0x90539540a26590538032a281827182317321532152103210))).map Grid.toRows)
private def box27773_10_gram23_run0 : Option (Grid 12) := box27773_10_gram23_run0Rows.map Grid.ofRows
private theorem box27773_10_gram23_run0_eq : (box27773_10_gram17_right.bind (run row27773Orientation.signs 12 0x90539540a26590538032a281827182317321532152103210)) = box27773_10_gram23_run0 := by decide +kernel

private theorem box27773_10_gram23_run : box27773_10_gram17_right.bind (run row27773Orientation.signs 12 0x90539540a26590538032a281827182317321532152103210) = box27773_10_gram23_run0 :=
  box27773_10_gram23_run0_eq

private def box27773_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram23_run0 0 0 0 5 (84614898436102) false).map Grid.toRows)
private def box27773_10_gram23_left : Option (Grid 12) := box27773_10_gram23_leftRows.map Grid.ofRows
private theorem box27773_10_gram23_left_eq : splitChild? row27773Orientation.signs box27773_10_gram23_run0 0 0 0 5 (84614898436102) false = box27773_10_gram23_left := by decide +kernel

private def box27773_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram23_run0 0 0 0 5 (84614898436102) true).map Grid.toRows)
private def box27773_10_gram23_right : Option (Grid 12) := box27773_10_gram23_rightRows.map Grid.ofRows
private theorem box27773_10_gram23_right_eq : splitChild? row27773Orientation.signs box27773_10_gram23_run0 0 0 0 5 (84614898436102) true = box27773_10_gram23_right := by decide +kernel

private def box27773_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram23_left.bind (run row27773Orientation.signs 32 0xb193b365b593b365b593b365b593b365b593b362b376b764b7a1b490b140b194b0649154b0627632b4906350954060a5b064a0839053b062a352a721a321b490954060a5a265a640a0839053b492b062a352a271a321a4509540a265a0656072a781a6219150a640a475a265b264b06471547054a083925390536372615260527532a281405182314231a321732143503250954053105210))).map Grid.toRows)
private def box27773_10_gram24_run0 : Option (Grid 12) := box27773_10_gram24_run0Rows.map Grid.ofRows
private theorem box27773_10_gram24_run0_eq : (box27773_10_gram23_left.bind (run row27773Orientation.signs 32 0xb193b365b593b365b593b365b593b365b593b362b376b764b7a1b490b140b194b0649154b0627632b4906350954060a5b064a0839053b062a352a721a321b490954060a5a265a640a0839053b492b062a352a271a321a4509540a265a0656072a781a6219150a640a475a265b264b06471547054a083925390536372615260527532a281405182314231a321732143503250954053105210)) = box27773_10_gram24_run0 := by decide +kernel

private def box27773_10_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram24_run0.bind (run row27773Orientation.signs 32 0xb193b365b593b365b593b365b593b365b593b362b376b764b7a1b490b140b194b0649154b0627632b4906350954060a5b064a0839053b062a352a721a321b490954060a5a265a640a0839053b492b062a352a271a321a450))).map Grid.toRows)
private def box27773_10_gram24_run32 : Option (Grid 12) := box27773_10_gram24_run32Rows.map Grid.ofRows
private theorem box27773_10_gram24_run32_eq : (box27773_10_gram24_run0.bind (run row27773Orientation.signs 32 0xb193b365b593b365b593b365b593b365b593b362b376b764b7a1b490b140b194b0649154b0627632b4906350954060a5b064a0839053b062a352a721a321b490954060a5a265a640a0839053b492b062a352a271a321a450)) = box27773_10_gram24_run32 := by decide +kernel

private def box27773_10_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram24_run32.bind (run row27773Orientation.signs 12 0xb193b365b593b365b593b365b593b365b593b362b376b764))).map Grid.toRows)
private def box27773_10_gram24_run64 : Option (Grid 12) := box27773_10_gram24_run64Rows.map Grid.ofRows
private theorem box27773_10_gram24_run64_eq : (box27773_10_gram24_run32.bind (run row27773Orientation.signs 12 0xb193b365b593b365b593b365b593b365b593b362b376b764)) = box27773_10_gram24_run64 := by decide +kernel

private theorem box27773_10_gram24_run : box27773_10_gram23_left.bind (run row27773Orientation.signs 76 0xb193b365b593b365b593b365b593b365b593b362b376b764b7a1b490b140b194b0649154b0627632b4906350954060a5b064a0839053b062a352a721a321b490954060a5a265a640a0839053b492b062a352a271a321a4509540a265a0656072a781a6219150a640a475a265b264b06471547054a083925390536372615260527532a281405182314231a321732143503250954053105210) = box27773_10_gram24_run64 :=
  run_from_eq row27773Orientation.signs 32 44 0xb193b365b593b365b593b365b593b365b593b362b376b764b7a1b490b140b194b0649154b0627632b4906350954060a5b064a0839053b062a352a721a321b490954060a5a265a640a0839053b492b062a352a271a321a4509540a265a0656072a781a6219150a640a475a265b264b06471547054a083925390536372615260527532a281405182314231a321732143503250954053105210 box27773_10_gram24_run0_eq (run_from_eq row27773Orientation.signs 32 12 0xb193b365b593b365b593b365b593b365b593b362b376b764b7a1b490b140b194b0649154b0627632b4906350954060a5b064a0839053b062a352a721a321b490954060a5a265a640a0839053b492b062a352a271a321a450 box27773_10_gram24_run32_eq (box27773_10_gram24_run64_eq))

private def box27773_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram24_run64 0 0 1 2 (81057317156416) false).map Grid.toRows)
private def box27773_10_gram24_left : Option (Grid 12) := box27773_10_gram24_leftRows.map Grid.ofRows
private theorem box27773_10_gram24_left_eq : splitChild? row27773Orientation.signs box27773_10_gram24_run64 0 0 1 2 (81057317156416) false = box27773_10_gram24_left := by decide +kernel

private def box27773_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram24_run64 0 0 1 2 (81057317156416) true).map Grid.toRows)
private def box27773_10_gram24_right : Option (Grid 12) := box27773_10_gram24_rightRows.map Grid.ofRows
private theorem box27773_10_gram24_right_eq : splitChild? row27773Orientation.signs box27773_10_gram24_run64 0 0 1 2 (81057317156416) true = box27773_10_gram24_right := by decide +kernel

private def box27773_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram24_left.bind (run row27773Orientation.signs 19 0xb56252ba52b6b2a5b265a265b593a283b362a3526352b2a1a2718271a721a321532152103210))).map Grid.toRows)
private def box27773_10_gram25_run0 : Option (Grid 12) := box27773_10_gram25_run0Rows.map Grid.ofRows
private theorem box27773_10_gram25_run0_eq : (box27773_10_gram24_left.bind (run row27773Orientation.signs 19 0xb56252ba52b6b2a5b265a265b593a283b362a3526352b2a1a2718271a721a321532152103210)) = box27773_10_gram25_run0 := by decide +kernel

private theorem box27773_10_gram25_run : box27773_10_gram24_left.bind (run row27773Orientation.signs 19 0xb56252ba52b6b2a5b265a265b593a283b362a3526352b2a1a2718271a721a321532152103210) = box27773_10_gram25_run0 :=
  box27773_10_gram25_run0_eq

def box27773_10_gram25 : Tree 12 := .close 19 0xb56252ba52b6b2a5b265a265b593a283b362a3526352b2a1a2718271a721a321532152103210
private theorem box27773_10_gram25_checked : box27773_10_gram25.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box27773_10_gram25_run (by decide +kernel)

private def box27773_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram24_right.bind (run row27773Orientation.signs 14 0xb2a5b265a265b593a283b362a3526352b2a1a2818231a32152103210))).map Grid.toRows)
private def box27773_10_gram26_run0 : Option (Grid 12) := box27773_10_gram26_run0Rows.map Grid.ofRows
private theorem box27773_10_gram26_run0_eq : (box27773_10_gram24_right.bind (run row27773Orientation.signs 14 0xb2a5b265a265b593a283b362a3526352b2a1a2818231a32152103210)) = box27773_10_gram26_run0 := by decide +kernel

private theorem box27773_10_gram26_run : box27773_10_gram24_right.bind (run row27773Orientation.signs 14 0xb2a5b265a265b593a283b362a3526352b2a1a2818231a32152103210) = box27773_10_gram26_run0 :=
  box27773_10_gram26_run0_eq

def box27773_10_gram26 : Tree 12 := .close 14 0xb2a5b265a265b593a283b362a3526352b2a1a2818231a32152103210
private theorem box27773_10_gram26_checked : box27773_10_gram26.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box27773_10_gram26_run (by decide +kernel)

def box27773_10_gram24 : Tree 12 := .split 76 0xb193b365b593b365b593b365b593b365b593b362b376b764b7a1b490b140b194b0649154b0627632b4906350954060a5b064a0839053b062a352a721a321b490954060a5a265a640a0839053b492b062a352a271a321a4509540a265a0656072a781a6219150a640a475a265b264b06471547054a083925390536372615260527532a281405182314231a321732143503250954053105210 1 2 (81057317156416) box27773_10_gram25 box27773_10_gram26
private theorem box27773_10_gram24_checked : box27773_10_gram24.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram23_left = true :=
  Tree.checkToFrom_split_eq box27773_10_gram24_run box27773_10_gram24_left_eq box27773_10_gram24_right_eq box27773_10_gram25_checked box27773_10_gram26_checked

private def box27773_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram23_right.bind (run row27773Orientation.signs 32 0x218686a5216561a2a162853282a1a26186216150a6b9a9b660a596b4a083a352a271a321b490a950a65096506450954086a560a5a265a065b064a0839053b492b062a352a781a2818271a721a621a32164509540a265b2647154a65392539053a3526352615260526042753242514051423143509540853053105210))).map Grid.toRows)
private def box27773_10_gram27_run0 : Option (Grid 12) := box27773_10_gram27_run0Rows.map Grid.ofRows
private theorem box27773_10_gram27_run0_eq : (box27773_10_gram23_right.bind (run row27773Orientation.signs 32 0x218686a5216561a2a162853282a1a26186216150a6b9a9b660a596b4a083a352a271a321b490a950a65096506450954086a560a5a265a065b064a0839053b492b062a352a781a2818271a721a621a32164509540a265b2647154a65392539053a3526352615260526042753242514051423143509540853053105210)) = box27773_10_gram27_run0 := by decide +kernel

private def box27773_10_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram27_run0.bind (run row27773Orientation.signs 30 0x218686a5216561a2a162853282a1a26186216150a6b9a9b660a596b4a083a352a271a321b490a950a65096506450954086a560a5a265a065b064a083))).map Grid.toRows)
private def box27773_10_gram27_run32 : Option (Grid 12) := box27773_10_gram27_run32Rows.map Grid.ofRows
private theorem box27773_10_gram27_run32_eq : (box27773_10_gram27_run0.bind (run row27773Orientation.signs 30 0x218686a5216561a2a162853282a1a26186216150a6b9a9b660a596b4a083a352a271a321b490a950a65096506450954086a560a5a265a065b064a083)) = box27773_10_gram27_run32 := by decide +kernel

private theorem box27773_10_gram27_run : box27773_10_gram23_right.bind (run row27773Orientation.signs 62 0x218686a5216561a2a162853282a1a26186216150a6b9a9b660a596b4a083a352a271a321b490a950a65096506450954086a560a5a265a065b064a0839053b492b062a352a781a2818271a721a621a32164509540a265b2647154a65392539053a3526352615260526042753242514051423143509540853053105210) = box27773_10_gram27_run32 :=
  run_from_eq row27773Orientation.signs 32 30 0x218686a5216561a2a162853282a1a26186216150a6b9a9b660a596b4a083a352a271a321b490a950a65096506450954086a560a5a265a065b064a0839053b492b062a352a781a2818271a721a621a32164509540a265b2647154a65392539053a3526352615260526042753242514051423143509540853053105210 box27773_10_gram27_run0_eq (box27773_10_gram27_run32_eq)

def box27773_10_gram27 : Tree 12 := .close 62 0x218686a5216561a2a162853282a1a26186216150a6b9a9b660a596b4a083a352a271a321b490a950a65096506450954086a560a5a265a065b064a0839053b492b062a352a781a2818271a721a621a32164509540a265b2647154a65392539053a3526352615260526042753242514051423143509540853053105210
private theorem box27773_10_gram27_checked : box27773_10_gram27.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box27773_10_gram27_run (by decide +kernel)

def box27773_10_gram23 : Tree 12 := .split 12 0x90539540a26590538032a281827182317321532152103210 0 5 (84614898436102) box27773_10_gram24 box27773_10_gram27
private theorem box27773_10_gram23_checked : box27773_10_gram23.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box27773_10_gram23_run box27773_10_gram23_left_eq box27773_10_gram23_right_eq box27773_10_gram24_checked box27773_10_gram27_checked

def box27773_10_gram17 : Tree 12 := .split 2 0x70324051 1 2 (72964231686107) box27773_10_gram18 box27773_10_gram23
private theorem box27773_10_gram17_checked : box27773_10_gram17.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box27773_10_gram17_run box27773_10_gram17_left_eq box27773_10_gram17_right_eq box27773_10_gram18_checked box27773_10_gram23_checked

private def box27773_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram16_right.bind (run row27773Orientation.signs 1 0x4051))).map Grid.toRows)
private def box27773_10_gram28_run0 : Option (Grid 12) := box27773_10_gram28_run0Rows.map Grid.ofRows
private theorem box27773_10_gram28_run0_eq : (box27773_10_gram16_right.bind (run row27773Orientation.signs 1 0x4051)) = box27773_10_gram28_run0 := by decide +kernel

private theorem box27773_10_gram28_run : box27773_10_gram16_right.bind (run row27773Orientation.signs 1 0x4051) = box27773_10_gram28_run0 :=
  box27773_10_gram28_run0_eq

private def box27773_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram28_run0 0 0 1 2 (72964231686107) false).map Grid.toRows)
private def box27773_10_gram28_left : Option (Grid 12) := box27773_10_gram28_leftRows.map Grid.ofRows
private theorem box27773_10_gram28_left_eq : splitChild? row27773Orientation.signs box27773_10_gram28_run0 0 0 1 2 (72964231686107) false = box27773_10_gram28_left := by decide +kernel

private def box27773_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram28_run0 0 0 1 2 (72964231686107) true).map Grid.toRows)
private def box27773_10_gram28_right : Option (Grid 12) := box27773_10_gram28_rightRows.map Grid.ofRows
private theorem box27773_10_gram28_right_eq : splitChild? row27773Orientation.signs box27773_10_gram28_run0 0 0 1 2 (72964231686107) true = box27773_10_gram28_right := by decide +kernel

private def box27773_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram28_left.bind (run row27773Orientation.signs 2 0xa2713210))).map Grid.toRows)
private def box27773_10_gram29_run0 : Option (Grid 12) := box27773_10_gram29_run0Rows.map Grid.ofRows
private theorem box27773_10_gram29_run0_eq : (box27773_10_gram28_left.bind (run row27773Orientation.signs 2 0xa2713210)) = box27773_10_gram29_run0 := by decide +kernel

private theorem box27773_10_gram29_run : box27773_10_gram28_left.bind (run row27773Orientation.signs 2 0xa2713210) = box27773_10_gram29_run0 :=
  box27773_10_gram29_run0_eq

private def box27773_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram29_run0 0 0 0 5 (107021585650406) false).map Grid.toRows)
private def box27773_10_gram29_left : Option (Grid 12) := box27773_10_gram29_leftRows.map Grid.ofRows
private theorem box27773_10_gram29_left_eq : splitChild? row27773Orientation.signs box27773_10_gram29_run0 0 0 0 5 (107021585650406) false = box27773_10_gram29_left := by decide +kernel

private def box27773_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram29_run0 0 0 0 5 (107021585650406) true).map Grid.toRows)
private def box27773_10_gram29_right : Option (Grid 12) := box27773_10_gram29_rightRows.map Grid.ofRows
private theorem box27773_10_gram29_right_eq : splitChild? row27773Orientation.signs box27773_10_gram29_run0 0 0 0 5 (107021585650406) true = box27773_10_gram29_right := by decide +kernel

private def box27773_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram29_left.bind (run row27773Orientation.signs 29 0x73a87154a352a1527532a271732173a8a781a7217154a1527532a32173a8a352a2818271a721a26571547532a621a3217321a265615253105210))).map Grid.toRows)
private def box27773_10_gram30_run0 : Option (Grid 12) := box27773_10_gram30_run0Rows.map Grid.ofRows
private theorem box27773_10_gram30_run0_eq : (box27773_10_gram29_left.bind (run row27773Orientation.signs 29 0x73a87154a352a1527532a271732173a8a781a7217154a1527532a32173a8a352a2818271a721a26571547532a621a3217321a265615253105210)) = box27773_10_gram30_run0 := by decide +kernel

private theorem box27773_10_gram30_run : box27773_10_gram29_left.bind (run row27773Orientation.signs 29 0x73a87154a352a1527532a271732173a8a781a7217154a1527532a32173a8a352a2818271a721a26571547532a621a3217321a265615253105210) = box27773_10_gram30_run0 :=
  box27773_10_gram30_run0_eq

private def box27773_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram30_run0 0 0 1 2 (64871146215797) false).map Grid.toRows)
private def box27773_10_gram30_left : Option (Grid 12) := box27773_10_gram30_leftRows.map Grid.ofRows
private theorem box27773_10_gram30_left_eq : splitChild? row27773Orientation.signs box27773_10_gram30_run0 0 0 1 2 (64871146215797) false = box27773_10_gram30_left := by decide +kernel

private def box27773_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram30_run0 0 0 1 2 (64871146215797) true).map Grid.toRows)
private def box27773_10_gram30_right : Option (Grid 12) := box27773_10_gram30_rightRows.map Grid.ofRows
private theorem box27773_10_gram30_right_eq : splitChild? row27773Orientation.signs box27773_10_gram30_run0 0 0 1 2 (64871146215797) true = box27773_10_gram30_right := by decide +kernel

private def box27773_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram30_left.bind (run row27773Orientation.signs 25 0xa182a152813282a1a281827182a5a2657154a283a352a15285327532813282a1a2718271a721a621a3217321532152103210))).map Grid.toRows)
private def box27773_10_gram31_run0 : Option (Grid 12) := box27773_10_gram31_run0Rows.map Grid.ofRows
private theorem box27773_10_gram31_run0_eq : (box27773_10_gram30_left.bind (run row27773Orientation.signs 25 0xa182a152813282a1a281827182a5a2657154a283a352a15285327532813282a1a2718271a721a621a3217321532152103210)) = box27773_10_gram31_run0 := by decide +kernel

private theorem box27773_10_gram31_run : box27773_10_gram30_left.bind (run row27773Orientation.signs 25 0xa182a152813282a1a281827182a5a2657154a283a352a15285327532813282a1a2718271a721a621a3217321532152103210) = box27773_10_gram31_run0 :=
  box27773_10_gram31_run0_eq

def box27773_10_gram31 : Tree 12 := .close 25 0xa182a152813282a1a281827182a5a2657154a283a352a15285327532813282a1a2718271a721a621a3217321532152103210
private theorem box27773_10_gram31_checked : box27773_10_gram31.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram30_left = true :=
  Tree.checkToFrom_close_eq box27773_10_gram31_run (by decide +kernel)

private def box27773_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram30_right.bind (run row27773Orientation.signs 10 0xa182a15282a1a2818271a2657154753252103210))).map Grid.toRows)
private def box27773_10_gram32_run0 : Option (Grid 12) := box27773_10_gram32_run0Rows.map Grid.ofRows
private theorem box27773_10_gram32_run0_eq : (box27773_10_gram30_right.bind (run row27773Orientation.signs 10 0xa182a15282a1a2818271a2657154753252103210)) = box27773_10_gram32_run0 := by decide +kernel

private theorem box27773_10_gram32_run : box27773_10_gram30_right.bind (run row27773Orientation.signs 10 0xa182a15282a1a2818271a2657154753252103210) = box27773_10_gram32_run0 :=
  box27773_10_gram32_run0_eq

def box27773_10_gram32 : Tree 12 := .close 10 0xa182a15282a1a2818271a2657154753252103210
private theorem box27773_10_gram32_checked : box27773_10_gram32.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram30_right = true :=
  Tree.checkToFrom_close_eq box27773_10_gram32_run (by decide +kernel)

def box27773_10_gram30 : Tree 12 := .split 29 0x73a87154a352a1527532a271732173a8a781a7217154a1527532a32173a8a352a2818271a721a26571547532a621a3217321a265615253105210 1 2 (64871146215797) box27773_10_gram31 box27773_10_gram32
private theorem box27773_10_gram30_checked : box27773_10_gram30.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram29_left = true :=
  Tree.checkToFrom_split_eq box27773_10_gram30_run box27773_10_gram30_left_eq box27773_10_gram30_right_eq box27773_10_gram31_checked box27773_10_gram32_checked

private def box27773_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram29_right.bind (run row27773Orientation.signs 32 0x52a3a253a38282a1a2718271a72171547543a15275327132a781a2818271732173a871547543a352a152a2818271a721732173a871547543a352a152753282a1a281a72173a8a352a152a2818271a7217154753273a882a1a721a321a265a6214350a2656152405153105210))).map Grid.toRows)
private def box27773_10_gram33_run0 : Option (Grid 12) := box27773_10_gram33_run0Rows.map Grid.ofRows
private theorem box27773_10_gram33_run0_eq : (box27773_10_gram29_right.bind (run row27773Orientation.signs 32 0x52a3a253a38282a1a2718271a72171547543a15275327132a781a2818271732173a871547543a352a152a2818271a721732173a871547543a352a152753282a1a281a72173a8a352a152a2818271a7217154753273a882a1a721a321a265a6214350a2656152405153105210)) = box27773_10_gram33_run0 := by decide +kernel

private def box27773_10_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram33_run0.bind (run row27773Orientation.signs 22 0x52a3a253a38282a1a2718271a72171547543a15275327132a781a2818271732173a871547543a352a152a281))).map Grid.toRows)
private def box27773_10_gram33_run32 : Option (Grid 12) := box27773_10_gram33_run32Rows.map Grid.ofRows
private theorem box27773_10_gram33_run32_eq : (box27773_10_gram33_run0.bind (run row27773Orientation.signs 22 0x52a3a253a38282a1a2718271a72171547543a15275327132a781a2818271732173a871547543a352a152a281)) = box27773_10_gram33_run32 := by decide +kernel

private theorem box27773_10_gram33_run : box27773_10_gram29_right.bind (run row27773Orientation.signs 54 0x52a3a253a38282a1a2718271a72171547543a15275327132a781a2818271732173a871547543a352a152a2818271a721732173a871547543a352a152753282a1a281a72173a8a352a152a2818271a7217154753273a882a1a721a321a265a6214350a2656152405153105210) = box27773_10_gram33_run32 :=
  run_from_eq row27773Orientation.signs 32 22 0x52a3a253a38282a1a2718271a72171547543a15275327132a781a2818271732173a871547543a352a152a2818271a721732173a871547543a352a152753282a1a281a72173a8a352a152a2818271a7217154753273a882a1a721a321a265a6214350a2656152405153105210 box27773_10_gram33_run0_eq (box27773_10_gram33_run32_eq)

def box27773_10_gram33 : Tree 12 := .close 54 0x52a3a253a38282a1a2718271a72171547543a15275327132a781a2818271732173a871547543a352a152a2818271a721732173a871547543a352a152753282a1a281a72173a8a352a152a2818271a7217154753273a882a1a721a321a265a6214350a2656152405153105210
private theorem box27773_10_gram33_checked : box27773_10_gram33.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram29_right = true :=
  Tree.checkToFrom_close_eq box27773_10_gram33_run (by decide +kernel)

def box27773_10_gram29 : Tree 12 := .split 2 0xa2713210 0 5 (107021585650406) box27773_10_gram30 box27773_10_gram33
private theorem box27773_10_gram29_checked : box27773_10_gram29.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box27773_10_gram29_run box27773_10_gram29_left_eq box27773_10_gram29_right_eq box27773_10_gram30_checked box27773_10_gram33_checked

private def box27773_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram28_right.bind (run row27773Orientation.signs 13 0xa0838032a321a265a621a2656152a28182714251823152103210))).map Grid.toRows)
private def box27773_10_gram34_run0 : Option (Grid 12) := box27773_10_gram34_run0Rows.map Grid.ofRows
private theorem box27773_10_gram34_run0_eq : (box27773_10_gram28_right.bind (run row27773Orientation.signs 13 0xa0838032a321a265a621a2656152a28182714251823152103210)) = box27773_10_gram34_run0 := by decide +kernel

private theorem box27773_10_gram34_run : box27773_10_gram28_right.bind (run row27773Orientation.signs 13 0xa0838032a321a265a621a2656152a28182714251823152103210) = box27773_10_gram34_run0 :=
  box27773_10_gram34_run0_eq

private def box27773_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram34_run0 0 0 0 5 (107021585650406) false).map Grid.toRows)
private def box27773_10_gram34_left : Option (Grid 12) := box27773_10_gram34_leftRows.map Grid.ofRows
private theorem box27773_10_gram34_left_eq : splitChild? row27773Orientation.signs box27773_10_gram34_run0 0 0 0 5 (107021585650406) false = box27773_10_gram34_left := by decide +kernel

private def box27773_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram34_run0 0 0 0 5 (107021585650406) true).map Grid.toRows)
private def box27773_10_gram34_right : Option (Grid 12) := box27773_10_gram34_rightRows.map Grid.ofRows
private theorem box27773_10_gram34_right_eq : splitChild? row27773Orientation.signs box27773_10_gram34_run0 0 0 0 5 (107021585650406) true = box27773_10_gram34_right := by decide +kernel

private def box27773_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram34_left.bind (run row27773Orientation.signs 32 0xb46364536352b342b49063b952b6b265b06596b4b593b243b043b342b490b296b06492539053b243b062b342b4909650645096409540b29660a5b064a0839053b062a621a321b4a09650a4506450435096409540a265a065b264b06492539053615260526042405142314350954053105210))).map Grid.toRows)
private def box27773_10_gram35_run0 : Option (Grid 12) := box27773_10_gram35_run0Rows.map Grid.ofRows
private theorem box27773_10_gram35_run0_eq : (box27773_10_gram34_left.bind (run row27773Orientation.signs 32 0xb46364536352b342b49063b952b6b265b06596b4b593b243b043b342b490b296b06492539053b243b062b342b4909650645096409540b29660a5b064a0839053b062a621a321b4a09650a4506450435096409540a265a065b264b06492539053615260526042405142314350954053105210)) = box27773_10_gram35_run0 := by decide +kernel

private def box27773_10_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram35_run0.bind (run row27773Orientation.signs 25 0xb46364536352b342b49063b952b6b265b06596b4b593b243b043b342b490b296b06492539053b243b062b342b49096506450))).map Grid.toRows)
private def box27773_10_gram35_run32 : Option (Grid 12) := box27773_10_gram35_run32Rows.map Grid.ofRows
private theorem box27773_10_gram35_run32_eq : (box27773_10_gram35_run0.bind (run row27773Orientation.signs 25 0xb46364536352b342b49063b952b6b265b06596b4b593b243b043b342b490b296b06492539053b243b062b342b49096506450)) = box27773_10_gram35_run32 := by decide +kernel

private theorem box27773_10_gram35_run : box27773_10_gram34_left.bind (run row27773Orientation.signs 57 0xb46364536352b342b49063b952b6b265b06596b4b593b243b043b342b490b296b06492539053b243b062b342b4909650645096409540b29660a5b064a0839053b062a621a321b4a09650a4506450435096409540a265a065b264b06492539053615260526042405142314350954053105210) = box27773_10_gram35_run32 :=
  run_from_eq row27773Orientation.signs 32 25 0xb46364536352b342b49063b952b6b265b06596b4b593b243b043b342b490b296b06492539053b243b062b342b4909650645096409540b29660a5b064a0839053b062a621a321b4a09650a4506450435096409540a265a065b264b06492539053615260526042405142314350954053105210 box27773_10_gram35_run0_eq (box27773_10_gram35_run32_eq)

def box27773_10_gram35 : Tree 12 := .close 57 0xb46364536352b342b49063b952b6b265b06596b4b593b243b043b342b490b296b06492539053b243b062b342b4909650645096409540b29660a5b064a0839053b062a621a321b4a09650a4506450435096409540a265a065b264b06492539053615260526042405142314350954053105210
private theorem box27773_10_gram35_checked : box27773_10_gram35.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram34_left = true :=
  Tree.checkToFrom_close_eq box27773_10_gram35_run (by decide +kernel)

private def box27773_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram34_right.bind (run row27773Orientation.signs 32 0xb094b064b4636453b043b36263526052b49063b952b6b365b265b06596b4b054b593b243b362b342b49096506450635063b9b296b065b064b5936053b243b342b4909650954063b9b296b065b064b59392539053b243b342b490965096409540b2969053b062b4a09650a4509540b296a08392539053b032a3219650964095409053954090536450635043509540a265a065b2649053605260424251405153105210))).map Grid.toRows)
private def box27773_10_gram36_run0 : Option (Grid 12) := box27773_10_gram36_run0Rows.map Grid.ofRows
private theorem box27773_10_gram36_run0_eq : (box27773_10_gram34_right.bind (run row27773Orientation.signs 32 0xb094b064b4636453b043b36263526052b49063b952b6b365b265b06596b4b054b593b243b362b342b49096506450635063b9b296b065b064b5936053b243b342b4909650954063b9b296b065b064b59392539053b243b342b490965096409540b2969053b062b4a09650a4509540b296a08392539053b032a3219650964095409053954090536450635043509540a265a065b2649053605260424251405153105210)) = box27773_10_gram36_run0 := by decide +kernel

private def box27773_10_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram36_run0.bind (run row27773Orientation.signs 32 0xb094b064b4636453b043b36263526052b49063b952b6b365b265b06596b4b054b593b243b362b342b49096506450635063b9b296b065b064b5936053b243b342b4909650954063b9b296b065b064b59392539053b243b342b490965096409540b296))).map Grid.toRows)
private def box27773_10_gram36_run32 : Option (Grid 12) := box27773_10_gram36_run32Rows.map Grid.ofRows
private theorem box27773_10_gram36_run32_eq : (box27773_10_gram36_run0.bind (run row27773Orientation.signs 32 0xb094b064b4636453b043b36263526052b49063b952b6b365b265b06596b4b054b593b243b362b342b49096506450635063b9b296b065b064b5936053b243b342b4909650954063b9b296b065b064b59392539053b243b342b490965096409540b296)) = box27773_10_gram36_run32 := by decide +kernel

private def box27773_10_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram36_run32.bind (run row27773Orientation.signs 17 0xb094b064b4636453b043b36263526052b49063b952b6b365b265b06596b4b054b593))).map Grid.toRows)
private def box27773_10_gram36_run64 : Option (Grid 12) := box27773_10_gram36_run64Rows.map Grid.ofRows
private theorem box27773_10_gram36_run64_eq : (box27773_10_gram36_run32.bind (run row27773Orientation.signs 17 0xb094b064b4636453b043b36263526052b49063b952b6b365b265b06596b4b054b593)) = box27773_10_gram36_run64 := by decide +kernel

private theorem box27773_10_gram36_run : box27773_10_gram34_right.bind (run row27773Orientation.signs 81 0xb094b064b4636453b043b36263526052b49063b952b6b365b265b06596b4b054b593b243b362b342b49096506450635063b9b296b065b064b5936053b243b342b4909650954063b9b296b065b064b59392539053b243b342b490965096409540b2969053b062b4a09650a4509540b296a08392539053b032a3219650964095409053954090536450635043509540a265a065b2649053605260424251405153105210) = box27773_10_gram36_run64 :=
  run_from_eq row27773Orientation.signs 32 49 0xb094b064b4636453b043b36263526052b49063b952b6b365b265b06596b4b054b593b243b362b342b49096506450635063b9b296b065b064b5936053b243b342b4909650954063b9b296b065b064b59392539053b243b342b490965096409540b2969053b062b4a09650a4509540b296a08392539053b032a3219650964095409053954090536450635043509540a265a065b2649053605260424251405153105210 box27773_10_gram36_run0_eq (run_from_eq row27773Orientation.signs 32 17 0xb094b064b4636453b043b36263526052b49063b952b6b365b265b06596b4b054b593b243b362b342b49096506450635063b9b296b065b064b5936053b243b342b4909650954063b9b296b065b064b59392539053b243b342b490965096409540b296 box27773_10_gram36_run32_eq (box27773_10_gram36_run64_eq))

def box27773_10_gram36 : Tree 12 := .close 81 0xb094b064b4636453b043b36263526052b49063b952b6b365b265b06596b4b054b593b243b362b342b49096506450635063b9b296b065b064b5936053b243b342b4909650954063b9b296b065b064b59392539053b243b342b490965096409540b2969053b062b4a09650a4509540b296a08392539053b032a3219650964095409053954090536450635043509540a265a065b2649053605260424251405153105210
private theorem box27773_10_gram36_checked : box27773_10_gram36.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box27773_10_gram36_run (by decide +kernel)

def box27773_10_gram34 : Tree 12 := .split 13 0xa0838032a321a265a621a2656152a28182714251823152103210 0 5 (107021585650406) box27773_10_gram35 box27773_10_gram36
private theorem box27773_10_gram34_checked : box27773_10_gram34.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram28_right = true :=
  Tree.checkToFrom_split_eq box27773_10_gram34_run box27773_10_gram34_left_eq box27773_10_gram34_right_eq box27773_10_gram35_checked box27773_10_gram36_checked

def box27773_10_gram28 : Tree 12 := .split 1 0x4051 1 2 (72964231686107) box27773_10_gram29 box27773_10_gram34
private theorem box27773_10_gram28_checked : box27773_10_gram28.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box27773_10_gram28_run box27773_10_gram28_left_eq box27773_10_gram28_right_eq box27773_10_gram29_checked box27773_10_gram34_checked

def box27773_10_gram16 : Tree 12 := .split 3 0x637276423210 0 5 (95818242043254) box27773_10_gram17 box27773_10_gram28
theorem box27773_10_gram16_checked : box27773_10_gram16.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box27773_10_gram16_run box27773_10_gram16_left_eq box27773_10_gram16_right_eq box27773_10_gram17_checked box27773_10_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
