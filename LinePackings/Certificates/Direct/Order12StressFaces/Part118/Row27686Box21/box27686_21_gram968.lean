module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram967_left.bind (run row27686Orientation.signs 3 0x765187a175a1))).map Grid.toRows)
private def box27686_21_gram968_run0 : Option (Grid 12) := box27686_21_gram968_run0Rows.map Grid.ofRows
private theorem box27686_21_gram968_run0_eq : (box27686_21_gram967_left.bind (run row27686Orientation.signs 3 0x765187a175a1)) = box27686_21_gram968_run0 := by decide +kernel

private theorem box27686_21_gram968_run : box27686_21_gram967_left.bind (run row27686Orientation.signs 3 0x765187a175a1) = box27686_21_gram968_run0 :=
  box27686_21_gram968_run0_eq

private def box27686_21_gram968_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram968_run0 0 0 3 7 (101062625376039) false).map Grid.toRows)
private def box27686_21_gram968_left : Option (Grid 12) := box27686_21_gram968_leftRows.map Grid.ofRows
private theorem box27686_21_gram968_left_eq : splitChild? row27686Orientation.signs box27686_21_gram968_run0 0 0 3 7 (101062625376039) false = box27686_21_gram968_left := by decide +kernel

private def box27686_21_gram968_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram968_run0 0 0 3 7 (101062625376039) true).map Grid.toRows)
private def box27686_21_gram968_right : Option (Grid 12) := box27686_21_gram968_rightRows.map Grid.ofRows
private theorem box27686_21_gram968_right_eq : splitChild? row27686Orientation.signs box27686_21_gram968_run0 0 0 3 7 (101062625376039) true = box27686_21_gram968_right := by decide +kernel

private def box27686_21_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram968_left.bind (run row27686Orientation.signs 11 0x918384738173637287a1918032709830817380737031))).map Grid.toRows)
private def box27686_21_gram969_run0 : Option (Grid 12) := box27686_21_gram969_run0Rows.map Grid.ofRows
private theorem box27686_21_gram969_run0_eq : (box27686_21_gram968_left.bind (run row27686Orientation.signs 11 0x918384738173637287a1918032709830817380737031)) = box27686_21_gram969_run0 := by decide +kernel

private theorem box27686_21_gram969_run : box27686_21_gram968_left.bind (run row27686Orientation.signs 11 0x918384738173637287a1918032709830817380737031) = box27686_21_gram969_run0 :=
  box27686_21_gram969_run0_eq

private def box27686_21_gram969_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram969_run0 0 0 1 7 (-36381919437511) false).map Grid.toRows)
private def box27686_21_gram969_left : Option (Grid 12) := box27686_21_gram969_leftRows.map Grid.ofRows
private theorem box27686_21_gram969_left_eq : splitChild? row27686Orientation.signs box27686_21_gram969_run0 0 0 1 7 (-36381919437511) false = box27686_21_gram969_left := by decide +kernel

private def box27686_21_gram969_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram969_run0 0 0 1 7 (-36381919437511) true).map Grid.toRows)
private def box27686_21_gram969_right : Option (Grid 12) := box27686_21_gram969_rightRows.map Grid.ofRows
private theorem box27686_21_gram969_right_eq : splitChild? row27686Orientation.signs box27686_21_gram969_run0 0 0 1 7 (-36381919437511) true = box27686_21_gram969_right := by decide +kernel

private def box27686_21_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram969_left.bind (run row27686Orientation.signs 10 0x879197417194917497839183817387a198719741))).map Grid.toRows)
private def box27686_21_gram970_run0 : Option (Grid 12) := box27686_21_gram970_run0Rows.map Grid.ofRows
private theorem box27686_21_gram970_run0_eq : (box27686_21_gram969_left.bind (run row27686Orientation.signs 10 0x879197417194917497839183817387a198719741)) = box27686_21_gram970_run0 := by decide +kernel

private theorem box27686_21_gram970_run : box27686_21_gram969_left.bind (run row27686Orientation.signs 10 0x879197417194917497839183817387a198719741) = box27686_21_gram970_run0 :=
  box27686_21_gram970_run0_eq

def box27686_21_gram970 : Tree 12 := .close 10 0x879197417194917497839183817387a198719741
private theorem box27686_21_gram970_checked : box27686_21_gram970.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram969_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram970_run (by decide +kernel)

private def box27686_21_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram969_right.bind (run row27686Orientation.signs 32 0x76536370608776534081849063706087765384a14081983190316370608764a5918381738073a653765387a163703270b3a87653607275a184a1a4715471a371537175417031))).map Grid.toRows)
private def box27686_21_gram971_run0 : Option (Grid 12) := box27686_21_gram971_run0Rows.map Grid.ofRows
private theorem box27686_21_gram971_run0_eq : (box27686_21_gram969_right.bind (run row27686Orientation.signs 32 0x76536370608776534081849063706087765384a14081983190316370608764a5918381738073a653765387a163703270b3a87653607275a184a1a4715471a371537175417031)) = box27686_21_gram971_run0 := by decide +kernel

private def box27686_21_gram971_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram971_run0.bind (run row27686Orientation.signs 3 0x765363706087))).map Grid.toRows)
private def box27686_21_gram971_run32 : Option (Grid 12) := box27686_21_gram971_run32Rows.map Grid.ofRows
private theorem box27686_21_gram971_run32_eq : (box27686_21_gram971_run0.bind (run row27686Orientation.signs 3 0x765363706087)) = box27686_21_gram971_run32 := by decide +kernel

private theorem box27686_21_gram971_run : box27686_21_gram969_right.bind (run row27686Orientation.signs 35 0x76536370608776534081849063706087765384a14081983190316370608764a5918381738073a653765387a163703270b3a87653607275a184a1a4715471a371537175417031) = box27686_21_gram971_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x76536370608776534081849063706087765384a14081983190316370608764a5918381738073a653765387a163703270b3a87653607275a184a1a4715471a371537175417031 box27686_21_gram971_run0_eq (box27686_21_gram971_run32_eq)

private def box27686_21_gram971_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram971_run32 0 0 1 10 (36381919437510) false).map Grid.toRows)
private def box27686_21_gram971_left : Option (Grid 12) := box27686_21_gram971_leftRows.map Grid.ofRows
private theorem box27686_21_gram971_left_eq : splitChild? row27686Orientation.signs box27686_21_gram971_run32 0 0 1 10 (36381919437510) false = box27686_21_gram971_left := by decide +kernel

private def box27686_21_gram971_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram971_run32 0 0 1 10 (36381919437510) true).map Grid.toRows)
private def box27686_21_gram971_right : Option (Grid 12) := box27686_21_gram971_rightRows.map Grid.ofRows
private theorem box27686_21_gram971_right_eq : splitChild? row27686Orientation.signs box27686_21_gram971_run32 0 0 1 10 (36381919437510) true = box27686_21_gram971_right := by decide +kernel

private def box27686_21_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram971_left.bind (run row27686Orientation.signs 32 0x82b6b253864086b996b8b3986087b58664a5857382735273a653763287a140815371849063709840964086406387608764a56375857481738073a653765387a175a184a154a153a1a471a371a45163708640))).map Grid.toRows)
private def box27686_21_gram972_run0 : Option (Grid 12) := box27686_21_gram972_run0Rows.map Grid.ofRows
private theorem box27686_21_gram972_run0_eq : (box27686_21_gram971_left.bind (run row27686Orientation.signs 32 0x82b6b253864086b996b8b3986087b58664a5857382735273a653763287a140815371849063709840964086406387608764a56375857481738073a653765387a175a184a154a153a1a471a371a45163708640)) = box27686_21_gram972_run0 := by decide +kernel

private def box27686_21_gram972_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram972_run0.bind (run row27686Orientation.signs 9 0x82b6b253864086b996b8b3986087b58664a5))).map Grid.toRows)
private def box27686_21_gram972_run32 : Option (Grid 12) := box27686_21_gram972_run32Rows.map Grid.ofRows
private theorem box27686_21_gram972_run32_eq : (box27686_21_gram972_run0.bind (run row27686Orientation.signs 9 0x82b6b253864086b996b8b3986087b58664a5)) = box27686_21_gram972_run32 := by decide +kernel

private theorem box27686_21_gram972_run : box27686_21_gram971_left.bind (run row27686Orientation.signs 41 0x82b6b253864086b996b8b3986087b58664a5857382735273a653763287a140815371849063709840964086406387608764a56375857481738073a653765387a175a184a154a153a1a471a371a45163708640) = box27686_21_gram972_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x82b6b253864086b996b8b3986087b58664a5857382735273a653763287a140815371849063709840964086406387608764a56375857481738073a653765387a175a184a154a153a1a471a371a45163708640 box27686_21_gram972_run0_eq (box27686_21_gram972_run32_eq)

def box27686_21_gram972 : Tree 12 := .close 41 0x82b6b253864086b996b8b3986087b58664a5857382735273a653763287a140815371849063709840964086406387608764a56375857481738073a653765387a175a184a154a153a1a471a371a45163708640
private theorem box27686_21_gram972_checked : box27686_21_gram972.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram971_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram972_run (by decide +kernel)

private def box27686_21_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram971_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b285b253864082b6b586b25385a16490864096b8b58664a585738273a6539031849063708640608764a59183527381738073a6537653408185715471537187a175a184a1))).map Grid.toRows)
private def box27686_21_gram973_run0 : Option (Grid 12) := box27686_21_gram973_run0Rows.map Grid.ofRows
private theorem box27686_21_gram973_run0_eq : (box27686_21_gram971_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b285b253864082b6b586b25385a16490864096b8b58664a585738273a6539031849063708640608764a59183527381738073a6537653408185715471537187a175a184a1)) = box27686_21_gram973_run0 := by decide +kernel

private def box27686_21_gram973_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram973_run0.bind (run row27686Orientation.signs 6 0x31203287218782b6b285b253))).map Grid.toRows)
private def box27686_21_gram973_run32 : Option (Grid 12) := box27686_21_gram973_run32Rows.map Grid.ofRows
private theorem box27686_21_gram973_run32_eq : (box27686_21_gram973_run0.bind (run row27686Orientation.signs 6 0x31203287218782b6b285b253)) = box27686_21_gram973_run32 := by decide +kernel

private theorem box27686_21_gram973_run : box27686_21_gram971_right.bind (run row27686Orientation.signs 38 0x31203287218782b6b285b253864082b6b586b25385a16490864096b8b58664a585738273a6539031849063708640608764a59183527381738073a6537653408185715471537187a175a184a1) = box27686_21_gram973_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x31203287218782b6b285b253864082b6b586b25385a16490864096b8b58664a585738273a6539031849063708640608764a59183527381738073a6537653408185715471537187a175a184a1 box27686_21_gram973_run0_eq (box27686_21_gram973_run32_eq)

def box27686_21_gram973 : Tree 12 := .close 38 0x31203287218782b6b285b253864082b6b586b25385a16490864096b8b58664a585738273a6539031849063708640608764a59183527381738073a6537653408185715471537187a175a184a1
private theorem box27686_21_gram973_checked : box27686_21_gram973.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram971_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram973_run (by decide +kernel)

def box27686_21_gram971 : Tree 12 := .split 35 0x76536370608776534081849063706087765384a14081983190316370608764a5918381738073a653765387a163703270b3a87653607275a184a1a4715471a371537175417031 1 10 (36381919437510) box27686_21_gram972 box27686_21_gram973
private theorem box27686_21_gram971_checked : box27686_21_gram971.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram969_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram971_run box27686_21_gram971_left_eq box27686_21_gram971_right_eq box27686_21_gram972_checked box27686_21_gram973_checked

def box27686_21_gram969 : Tree 12 := .split 11 0x918384738173637287a1918032709830817380737031 1 7 (-36381919437511) box27686_21_gram970 box27686_21_gram971
private theorem box27686_21_gram969_checked : box27686_21_gram969.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram968_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram969_run box27686_21_gram969_left_eq box27686_21_gram969_right_eq box27686_21_gram970_checked box27686_21_gram971_checked

private def box27686_21_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram968_right.bind (run row27686Orientation.signs 16 0xb193b183b3989831903191838173637287a132709830b7839173817380737031))).map Grid.toRows)
private def box27686_21_gram974_run0 : Option (Grid 12) := box27686_21_gram974_run0Rows.map Grid.ofRows
private theorem box27686_21_gram974_run0_eq : (box27686_21_gram968_right.bind (run row27686Orientation.signs 16 0xb193b183b3989831903191838173637287a132709830b7839173817380737031)) = box27686_21_gram974_run0 := by decide +kernel

private theorem box27686_21_gram974_run : box27686_21_gram968_right.bind (run row27686Orientation.signs 16 0xb193b183b3989831903191838173637287a132709830b7839173817380737031) = box27686_21_gram974_run0 :=
  box27686_21_gram974_run0_eq

private def box27686_21_gram974_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram974_run0 0 0 1 7 (-36381919437511) false).map Grid.toRows)
private def box27686_21_gram974_left : Option (Grid 12) := box27686_21_gram974_leftRows.map Grid.ofRows
private theorem box27686_21_gram974_left_eq : splitChild? row27686Orientation.signs box27686_21_gram974_run0 0 0 1 7 (-36381919437511) false = box27686_21_gram974_left := by decide +kernel

private def box27686_21_gram974_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram974_run0 0 0 1 7 (-36381919437511) true).map Grid.toRows)
private def box27686_21_gram974_right : Option (Grid 12) := box27686_21_gram974_rightRows.map Grid.ofRows
private theorem box27686_21_gram974_right_eq : splitChild? row27686Orientation.signs box27686_21_gram974_run0 0 0 1 7 (-36381919437511) true = box27686_21_gram974_right := by decide +kernel

private def box27686_21_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram974_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490))).map Grid.toRows)
private def box27686_21_gram975_run0 : Option (Grid 12) := box27686_21_gram975_run0Rows.map Grid.ofRows
private theorem box27686_21_gram975_run0_eq : (box27686_21_gram974_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490)) = box27686_21_gram975_run0 := by decide +kernel

private theorem box27686_21_gram975_run : box27686_21_gram974_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490) = box27686_21_gram975_run0 :=
  box27686_21_gram975_run0_eq

def box27686_21_gram975 : Tree 12 := .close 6 0x8174817387a184a1a4718490
private theorem box27686_21_gram975_checked : box27686_21_gram975.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram974_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram975_run (by decide +kernel)

private def box27686_21_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram974_right.bind (run row27686Orientation.signs 31 0x31203287218782b6b2a1a2718640b1a964a521738073a653ba814081ba7163703270b197a98397837653607284a1b7817081a4715471a371973170318490))).map Grid.toRows)
private def box27686_21_gram976_run0 : Option (Grid 12) := box27686_21_gram976_run0Rows.map Grid.ofRows
private theorem box27686_21_gram976_run0_eq : (box27686_21_gram974_right.bind (run row27686Orientation.signs 31 0x31203287218782b6b2a1a2718640b1a964a521738073a653ba814081ba7163703270b197a98397837653607284a1b7817081a4715471a371973170318490)) = box27686_21_gram976_run0 := by decide +kernel

private theorem box27686_21_gram976_run : box27686_21_gram974_right.bind (run row27686Orientation.signs 31 0x31203287218782b6b2a1a2718640b1a964a521738073a653ba814081ba7163703270b197a98397837653607284a1b7817081a4715471a371973170318490) = box27686_21_gram976_run0 :=
  box27686_21_gram976_run0_eq

def box27686_21_gram976 : Tree 12 := .close 31 0x31203287218782b6b2a1a2718640b1a964a521738073a653ba814081ba7163703270b197a98397837653607284a1b7817081a4715471a371973170318490
private theorem box27686_21_gram976_checked : box27686_21_gram976.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram974_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram976_run (by decide +kernel)

def box27686_21_gram974 : Tree 12 := .split 16 0xb193b183b3989831903191838173637287a132709830b7839173817380737031 1 7 (-36381919437511) box27686_21_gram975 box27686_21_gram976
private theorem box27686_21_gram974_checked : box27686_21_gram974.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram968_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram974_run box27686_21_gram974_left_eq box27686_21_gram974_right_eq box27686_21_gram975_checked box27686_21_gram976_checked

def box27686_21_gram968 : Tree 12 := .split 3 0x765187a175a1 3 7 (101062625376039) box27686_21_gram969 box27686_21_gram974
theorem box27686_21_gram968_checked : box27686_21_gram968.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram967_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram968_run box27686_21_gram968_left_eq box27686_21_gram968_right_eq box27686_21_gram969_checked box27686_21_gram974_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
