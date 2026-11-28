module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram889_left.bind (run row27686Orientation.signs 7 0x708176518173807387a175a1a471))).map Grid.toRows)
private def box27686_19_gram890_run0 : Option (Grid 12) := box27686_19_gram890_run0Rows.map Grid.ofRows
private theorem box27686_19_gram890_run0_eq : (box27686_19_gram889_left.bind (run row27686Orientation.signs 7 0x708176518173807387a175a1a471)) = box27686_19_gram890_run0 := by decide +kernel

private theorem box27686_19_gram890_run : box27686_19_gram889_left.bind (run row27686Orientation.signs 7 0x708176518173807387a175a1a471) = box27686_19_gram890_run0 :=
  box27686_19_gram890_run0_eq

private def box27686_19_gram890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram890_run0 0 0 3 7 (100432137046965) false).map Grid.toRows)
private def box27686_19_gram890_left : Option (Grid 12) := box27686_19_gram890_leftRows.map Grid.ofRows
private theorem box27686_19_gram890_left_eq : splitChild? row27686Orientation.signs box27686_19_gram890_run0 0 0 3 7 (100432137046965) false = box27686_19_gram890_left := by decide +kernel

private def box27686_19_gram890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram890_run0 0 0 3 7 (100432137046965) true).map Grid.toRows)
private def box27686_19_gram890_right : Option (Grid 12) := box27686_19_gram890_rightRows.map Grid.ofRows
private theorem box27686_19_gram890_right_eq : splitChild? row27686Orientation.signs box27686_19_gram890_run0 0 0 3 7 (100432137046965) true = box27686_19_gram890_right := by decide +kernel

private def box27686_19_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram890_left.bind (run row27686Orientation.signs 10 0x918384738173637287a191803270983080737031))).map Grid.toRows)
private def box27686_19_gram891_run0 : Option (Grid 12) := box27686_19_gram891_run0Rows.map Grid.ofRows
private theorem box27686_19_gram891_run0_eq : (box27686_19_gram890_left.bind (run row27686Orientation.signs 10 0x918384738173637287a191803270983080737031)) = box27686_19_gram891_run0 := by decide +kernel

private theorem box27686_19_gram891_run : box27686_19_gram890_left.bind (run row27686Orientation.signs 10 0x918384738173637287a191803270983080737031) = box27686_19_gram891_run0 :=
  box27686_19_gram891_run0_eq

private def box27686_19_gram891_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram891_run0 0 0 1 7 (-35337628032461) false).map Grid.toRows)
private def box27686_19_gram891_left : Option (Grid 12) := box27686_19_gram891_leftRows.map Grid.ofRows
private theorem box27686_19_gram891_left_eq : splitChild? row27686Orientation.signs box27686_19_gram891_run0 0 0 1 7 (-35337628032461) false = box27686_19_gram891_left := by decide +kernel

private def box27686_19_gram891_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram891_run0 0 0 1 7 (-35337628032461) true).map Grid.toRows)
private def box27686_19_gram891_right : Option (Grid 12) := box27686_19_gram891_rightRows.map Grid.ofRows
private theorem box27686_19_gram891_right_eq : splitChild? row27686Orientation.signs box27686_19_gram891_run0 0 0 1 7 (-35337628032461) true = box27686_19_gram891_right := by decide +kernel

private def box27686_19_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram891_left.bind (run row27686Orientation.signs 14 0x9871974171949174817497839183817387a184a19871a47197418490))).map Grid.toRows)
private def box27686_19_gram892_run0 : Option (Grid 12) := box27686_19_gram892_run0Rows.map Grid.ofRows
private theorem box27686_19_gram892_run0_eq : (box27686_19_gram891_left.bind (run row27686Orientation.signs 14 0x9871974171949174817497839183817387a184a19871a47197418490)) = box27686_19_gram892_run0 := by decide +kernel

private theorem box27686_19_gram892_run : box27686_19_gram891_left.bind (run row27686Orientation.signs 14 0x9871974171949174817497839183817387a184a19871a47197418490) = box27686_19_gram892_run0 :=
  box27686_19_gram892_run0_eq

def box27686_19_gram892 : Tree 12 := .close 14 0x9871974171949174817497839183817387a184a19871a47197418490
private theorem box27686_19_gram892_checked : box27686_19_gram892.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram891_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram892_run (by decide +kernel)

private def box27686_19_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram891_right.bind (run row27686Orientation.signs 32 0x64876087b5868673763263877632638764a5a653763263706387763263877632637063a87632a671864063a864a561a56173a6534081a6718541849063708640608764a561a56173a653765384a14081a671983190318490637060878573817361738073765387a184a1637060875273817380737653537163707653547163703270b3a87653607287a175a1a471a37175417031))).map Grid.toRows)
private def box27686_19_gram893_run0 : Option (Grid 12) := box27686_19_gram893_run0Rows.map Grid.ofRows
private theorem box27686_19_gram893_run0_eq : (box27686_19_gram891_right.bind (run row27686Orientation.signs 32 0x64876087b5868673763263877632638764a5a653763263706387763263877632637063a87632a671864063a864a561a56173a6534081a6718541849063708640608764a561a56173a653765384a14081a671983190318490637060878573817361738073765387a184a1637060875273817380737653537163707653547163703270b3a87653607287a175a1a471a37175417031)) = box27686_19_gram893_run0 := by decide +kernel

private def box27686_19_gram893_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram893_run0.bind (run row27686Orientation.signs 32 0x64876087b5868673763263877632638764a5a653763263706387763263877632637063a87632a671864063a864a561a56173a6534081a6718541849063708640608764a561a56173a653765384a14081a6719831))).map Grid.toRows)
private def box27686_19_gram893_run32 : Option (Grid 12) := box27686_19_gram893_run32Rows.map Grid.ofRows
private theorem box27686_19_gram893_run32_eq : (box27686_19_gram893_run0.bind (run row27686Orientation.signs 32 0x64876087b5868673763263877632638764a5a653763263706387763263877632637063a87632a671864063a864a561a56173a6534081a6718541849063708640608764a561a56173a653765384a14081a6719831)) = box27686_19_gram893_run32 := by decide +kernel

private def box27686_19_gram893_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram893_run32.bind (run row27686Orientation.signs 10 0x64876087b5868673763263877632638764a5a653))).map Grid.toRows)
private def box27686_19_gram893_run64 : Option (Grid 12) := box27686_19_gram893_run64Rows.map Grid.ofRows
private theorem box27686_19_gram893_run64_eq : (box27686_19_gram893_run32.bind (run row27686Orientation.signs 10 0x64876087b5868673763263877632638764a5a653)) = box27686_19_gram893_run64 := by decide +kernel

private theorem box27686_19_gram893_run : box27686_19_gram891_right.bind (run row27686Orientation.signs 74 0x64876087b5868673763263877632638764a5a653763263706387763263877632637063a87632a671864063a864a561a56173a6534081a6718541849063708640608764a561a56173a653765384a14081a671983190318490637060878573817361738073765387a184a1637060875273817380737653537163707653547163703270b3a87653607287a175a1a471a37175417031) = box27686_19_gram893_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x64876087b5868673763263877632638764a5a653763263706387763263877632637063a87632a671864063a864a561a56173a6534081a6718541849063708640608764a561a56173a653765384a14081a671983190318490637060878573817361738073765387a184a1637060875273817380737653537163707653547163703270b3a87653607287a175a1a471a37175417031 box27686_19_gram893_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x64876087b5868673763263877632638764a5a653763263706387763263877632637063a87632a671864063a864a561a56173a6534081a6718541849063708640608764a561a56173a653765384a14081a6719831 box27686_19_gram893_run32_eq (box27686_19_gram893_run64_eq))

private def box27686_19_gram893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram893_run64 0 0 1 10 (35337628032460) false).map Grid.toRows)
private def box27686_19_gram893_left : Option (Grid 12) := box27686_19_gram893_leftRows.map Grid.ofRows
private theorem box27686_19_gram893_left_eq : splitChild? row27686Orientation.signs box27686_19_gram893_run64 0 0 1 10 (35337628032460) false = box27686_19_gram893_left := by decide +kernel

private def box27686_19_gram893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram893_run64 0 0 1 10 (35337628032460) true).map Grid.toRows)
private def box27686_19_gram893_right : Option (Grid 12) := box27686_19_gram893_rightRows.map Grid.ofRows
private theorem box27686_19_gram893_right_eq : splitChild? row27686Orientation.signs box27686_19_gram893_run64 0 0 1 10 (35337628032460) true = box27686_19_gram893_right := by decide +kernel

private def box27686_19_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram893_left.bind (run row27686Orientation.signs 32 0x2098928798b692b682b6b2859783857382735273b253925387a195a153718541754198409640864096b86087b58664a5a983527381738073a65387a175a184a154a1a471a371a4518640))).map Grid.toRows)
private def box27686_19_gram894_run0 : Option (Grid 12) := box27686_19_gram894_run0Rows.map Grid.ofRows
private theorem box27686_19_gram894_run0_eq : (box27686_19_gram893_left.bind (run row27686Orientation.signs 32 0x2098928798b692b682b6b2859783857382735273b253925387a195a153718541754198409640864096b86087b58664a5a983527381738073a65387a175a184a154a1a471a371a4518640)) = box27686_19_gram894_run0 := by decide +kernel

private def box27686_19_gram894_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram894_run0.bind (run row27686Orientation.signs 5 0x2098928798b692b682b6))).map Grid.toRows)
private def box27686_19_gram894_run32 : Option (Grid 12) := box27686_19_gram894_run32Rows.map Grid.ofRows
private theorem box27686_19_gram894_run32_eq : (box27686_19_gram894_run0.bind (run row27686Orientation.signs 5 0x2098928798b692b682b6)) = box27686_19_gram894_run32 := by decide +kernel

private theorem box27686_19_gram894_run : box27686_19_gram893_left.bind (run row27686Orientation.signs 37 0x2098928798b692b682b6b2859783857382735273b253925387a195a153718541754198409640864096b86087b58664a5a983527381738073a65387a175a184a154a1a471a371a4518640) = box27686_19_gram894_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x2098928798b692b682b6b2859783857382735273b253925387a195a153718541754198409640864096b86087b58664a5a983527381738073a65387a175a184a154a1a471a371a4518640 box27686_19_gram894_run0_eq (box27686_19_gram894_run32_eq)

def box27686_19_gram894 : Tree 12 := .close 37 0x2098928798b692b682b6b2859783857382735273b253925387a195a153718541754198409640864096b86087b58664a5a983527381738073a65387a175a184a154a1a471a371a4518640
private theorem box27686_19_gram894_checked : box27686_19_gram894.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram893_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram894_run (by decide +kernel)

private def box27686_19_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram893_right.bind (run row27686Orientation.signs 19 0x31203287218782b6b28582735273b25385a18571537182b6b58685735273b25387a175a18640))).map Grid.toRows)
private def box27686_19_gram895_run0 : Option (Grid 12) := box27686_19_gram895_run0Rows.map Grid.ofRows
private theorem box27686_19_gram895_run0_eq : (box27686_19_gram893_right.bind (run row27686Orientation.signs 19 0x31203287218782b6b28582735273b25385a18571537182b6b58685735273b25387a175a18640)) = box27686_19_gram895_run0 := by decide +kernel

private theorem box27686_19_gram895_run : box27686_19_gram893_right.bind (run row27686Orientation.signs 19 0x31203287218782b6b28582735273b25385a18571537182b6b58685735273b25387a175a18640) = box27686_19_gram895_run0 :=
  box27686_19_gram895_run0_eq

def box27686_19_gram895 : Tree 12 := .close 19 0x31203287218782b6b28582735273b25385a18571537182b6b58685735273b25387a175a18640
private theorem box27686_19_gram895_checked : box27686_19_gram895.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram893_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram895_run (by decide +kernel)

def box27686_19_gram893 : Tree 12 := .split 74 0x64876087b5868673763263877632638764a5a653763263706387763263877632637063a87632a671864063a864a561a56173a6534081a6718541849063708640608764a561a56173a653765384a14081a671983190318490637060878573817361738073765387a184a1637060875273817380737653537163707653547163703270b3a87653607287a175a1a471a37175417031 1 10 (35337628032460) box27686_19_gram894 box27686_19_gram895
private theorem box27686_19_gram893_checked : box27686_19_gram893.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram891_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram893_run box27686_19_gram893_left_eq box27686_19_gram893_right_eq box27686_19_gram894_checked box27686_19_gram895_checked

def box27686_19_gram891 : Tree 12 := .split 10 0x918384738173637287a191803270983080737031 1 7 (-35337628032461) box27686_19_gram892 box27686_19_gram893
private theorem box27686_19_gram891_checked : box27686_19_gram891.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram890_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram891_run box27686_19_gram891_left_eq box27686_19_gram891_right_eq box27686_19_gram892_checked box27686_19_gram893_checked

private def box27686_19_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram890_right.bind (run row27686Orientation.signs 32 0x6473645163704387b193b183765354a1a4814081849043906370b398607284a1a481708140819831903180318490918381737653637287a132709830b78384739173817380737653637270313270))).map Grid.toRows)
private def box27686_19_gram896_run0 : Option (Grid 12) := box27686_19_gram896_run0Rows.map Grid.ofRows
private theorem box27686_19_gram896_run0_eq : (box27686_19_gram890_right.bind (run row27686Orientation.signs 32 0x6473645163704387b193b183765354a1a4814081849043906370b398607284a1a481708140819831903180318490918381737653637287a132709830b78384739173817380737653637270313270)) = box27686_19_gram896_run0 := by decide +kernel

private def box27686_19_gram896_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram896_run0.bind (run row27686Orientation.signs 7 0x6473645163704387b193b1837653))).map Grid.toRows)
private def box27686_19_gram896_run32 : Option (Grid 12) := box27686_19_gram896_run32Rows.map Grid.ofRows
private theorem box27686_19_gram896_run32_eq : (box27686_19_gram896_run0.bind (run row27686Orientation.signs 7 0x6473645163704387b193b1837653)) = box27686_19_gram896_run32 := by decide +kernel

private theorem box27686_19_gram896_run : box27686_19_gram890_right.bind (run row27686Orientation.signs 39 0x6473645163704387b193b183765354a1a4814081849043906370b398607284a1a481708140819831903180318490918381737653637287a132709830b78384739173817380737653637270313270) = box27686_19_gram896_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x6473645163704387b193b183765354a1a4814081849043906370b398607284a1a481708140819831903180318490918381737653637287a132709830b78384739173817380737653637270313270 box27686_19_gram896_run0_eq (box27686_19_gram896_run32_eq)

private def box27686_19_gram896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram896_run32 0 0 1 7 (-35337628032461) false).map Grid.toRows)
private def box27686_19_gram896_left : Option (Grid 12) := box27686_19_gram896_leftRows.map Grid.ofRows
private theorem box27686_19_gram896_left_eq : splitChild? row27686Orientation.signs box27686_19_gram896_run32 0 0 1 7 (-35337628032461) false = box27686_19_gram896_left := by decide +kernel

private def box27686_19_gram896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram896_run32 0 0 1 7 (-35337628032461) true).map Grid.toRows)
private def box27686_19_gram896_right : Option (Grid 12) := box27686_19_gram896_rightRows.map Grid.ofRows
private theorem box27686_19_gram896_right_eq : splitChild? row27686Orientation.signs box27686_19_gram896_run32 0 0 1 7 (-35337628032461) true = box27686_19_gram896_right := by decide +kernel

private def box27686_19_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram896_left.bind (run row27686Orientation.signs 3 0x817484a1a471))).map Grid.toRows)
private def box27686_19_gram897_run0 : Option (Grid 12) := box27686_19_gram897_run0Rows.map Grid.ofRows
private theorem box27686_19_gram897_run0_eq : (box27686_19_gram896_left.bind (run row27686Orientation.signs 3 0x817484a1a471)) = box27686_19_gram897_run0 := by decide +kernel

private theorem box27686_19_gram897_run : box27686_19_gram896_left.bind (run row27686Orientation.signs 3 0x817484a1a471) = box27686_19_gram897_run0 :=
  box27686_19_gram897_run0_eq

def box27686_19_gram897 : Tree 12 := .close 3 0x817484a1a471
private theorem box27686_19_gram897_checked : box27686_19_gram897.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram896_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram897_run (by decide +kernel)

private def box27686_19_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram896_right.bind (run row27686Orientation.signs 32 0x80b990b8b062b2a1a2719831b1a96087217380736072763287a1ba817081ba716370327063b996b8b1976087a9839783817380737653607287a175a1b7817081a371973170318640))).map Grid.toRows)
private def box27686_19_gram898_run0 : Option (Grid 12) := box27686_19_gram898_run0Rows.map Grid.ofRows
private theorem box27686_19_gram898_run0_eq : (box27686_19_gram896_right.bind (run row27686Orientation.signs 32 0x80b990b8b062b2a1a2719831b1a96087217380736072763287a1ba817081ba716370327063b996b8b1976087a9839783817380737653607287a175a1b7817081a371973170318640)) = box27686_19_gram898_run0 := by decide +kernel

private def box27686_19_gram898_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram898_run0.bind (run row27686Orientation.signs 4 0x80b990b8b062b2a1))).map Grid.toRows)
private def box27686_19_gram898_run32 : Option (Grid 12) := box27686_19_gram898_run32Rows.map Grid.ofRows
private theorem box27686_19_gram898_run32_eq : (box27686_19_gram898_run0.bind (run row27686Orientation.signs 4 0x80b990b8b062b2a1)) = box27686_19_gram898_run32 := by decide +kernel

private theorem box27686_19_gram898_run : box27686_19_gram896_right.bind (run row27686Orientation.signs 36 0x80b990b8b062b2a1a2719831b1a96087217380736072763287a1ba817081ba716370327063b996b8b1976087a9839783817380737653607287a175a1b7817081a371973170318640) = box27686_19_gram898_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x80b990b8b062b2a1a2719831b1a96087217380736072763287a1ba817081ba716370327063b996b8b1976087a9839783817380737653607287a175a1b7817081a371973170318640 box27686_19_gram898_run0_eq (box27686_19_gram898_run32_eq)

def box27686_19_gram898 : Tree 12 := .close 36 0x80b990b8b062b2a1a2719831b1a96087217380736072763287a1ba817081ba716370327063b996b8b1976087a9839783817380737653607287a175a1b7817081a371973170318640
private theorem box27686_19_gram898_checked : box27686_19_gram898.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram896_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram898_run (by decide +kernel)

def box27686_19_gram896 : Tree 12 := .split 39 0x6473645163704387b193b183765354a1a4814081849043906370b398607284a1a481708140819831903180318490918381737653637287a132709830b78384739173817380737653637270313270 1 7 (-35337628032461) box27686_19_gram897 box27686_19_gram898
private theorem box27686_19_gram896_checked : box27686_19_gram896.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram890_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram896_run box27686_19_gram896_left_eq box27686_19_gram896_right_eq box27686_19_gram897_checked box27686_19_gram898_checked

def box27686_19_gram890 : Tree 12 := .split 7 0x708176518173807387a175a1a471 3 7 (100432137046965) box27686_19_gram891 box27686_19_gram896
theorem box27686_19_gram890_checked : box27686_19_gram890.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram889_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram890_run box27686_19_gram890_left_eq box27686_19_gram890_right_eq box27686_19_gram891_checked box27686_19_gram896_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
