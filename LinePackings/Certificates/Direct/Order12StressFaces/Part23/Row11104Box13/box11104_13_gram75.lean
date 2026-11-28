module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box13.Bounds

/-! # Gram checks for row 11104 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11104_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram51_right.bind (run row11104Orientation.signs 2 0x87635163))).map Grid.toRows)
private def box11104_13_gram75_run0 : Option (Grid 12) := box11104_13_gram75_run0Rows.map Grid.ofRows
private theorem box11104_13_gram75_run0_eq : (box11104_13_gram51_right.bind (run row11104Orientation.signs 2 0x87635163)) = box11104_13_gram75_run0 := by decide +kernel

private theorem box11104_13_gram75_run : box11104_13_gram51_right.bind (run row11104Orientation.signs 2 0x87635163) = box11104_13_gram75_run0 :=
  box11104_13_gram75_run0_eq

private def box11104_13_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram75_run0 0 0 3 4 (47036072955622) false).map Grid.toRows)
private def box11104_13_gram75_left : Option (Grid 12) := box11104_13_gram75_leftRows.map Grid.ofRows
private theorem box11104_13_gram75_left_eq : splitChild? row11104Orientation.signs box11104_13_gram75_run0 0 0 3 4 (47036072955622) false = box11104_13_gram75_left := by decide +kernel

private def box11104_13_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram75_run0 0 0 3 4 (47036072955622) true).map Grid.toRows)
private def box11104_13_gram75_right : Option (Grid 12) := box11104_13_gram75_rightRows.map Grid.ofRows
private theorem box11104_13_gram75_right_eq : splitChild? row11104Orientation.signs box11104_13_gram75_run0 0 0 3 4 (47036072955622) true = box11104_13_gram75_right := by decide +kernel

private def box11104_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram75_left.bind (run row11104Orientation.signs 3 0x324065434031))).map Grid.toRows)
private def box11104_13_gram76_run0 : Option (Grid 12) := box11104_13_gram76_run0Rows.map Grid.ofRows
private theorem box11104_13_gram76_run0_eq : (box11104_13_gram75_left.bind (run row11104Orientation.signs 3 0x324065434031)) = box11104_13_gram76_run0 := by decide +kernel

private theorem box11104_13_gram76_run : box11104_13_gram75_left.bind (run row11104Orientation.signs 3 0x324065434031) = box11104_13_gram76_run0 :=
  box11104_13_gram76_run0_eq

private def box11104_13_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram76_run0 0 0 3 6 (100977816314119) false).map Grid.toRows)
private def box11104_13_gram76_left : Option (Grid 12) := box11104_13_gram76_leftRows.map Grid.ofRows
private theorem box11104_13_gram76_left_eq : splitChild? row11104Orientation.signs box11104_13_gram76_run0 0 0 3 6 (100977816314119) false = box11104_13_gram76_left := by decide +kernel

private def box11104_13_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram76_run0 0 0 3 6 (100977816314119) true).map Grid.toRows)
private def box11104_13_gram76_right : Option (Grid 12) := box11104_13_gram76_rightRows.map Grid.ofRows
private theorem box11104_13_gram76_right_eq : splitChild? row11104Orientation.signs box11104_13_gram76_run0 0 0 3 6 (100977816314119) true = box11104_13_gram76_right := by decide +kernel

private def box11104_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram76_left.bind (run row11104Orientation.signs 3 0x756272637163))).map Grid.toRows)
private def box11104_13_gram77_run0 : Option (Grid 12) := box11104_13_gram77_run0Rows.map Grid.ofRows
private theorem box11104_13_gram77_run0_eq : (box11104_13_gram76_left.bind (run row11104Orientation.signs 3 0x756272637163)) = box11104_13_gram77_run0 := by decide +kernel

private theorem box11104_13_gram77_run : box11104_13_gram76_left.bind (run row11104Orientation.signs 3 0x756272637163) = box11104_13_gram77_run0 :=
  box11104_13_gram77_run0_eq

private def box11104_13_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram77_run0 0 0 3 4 (37359182528975) false).map Grid.toRows)
private def box11104_13_gram77_left : Option (Grid 12) := box11104_13_gram77_leftRows.map Grid.ofRows
private theorem box11104_13_gram77_left_eq : splitChild? row11104Orientation.signs box11104_13_gram77_run0 0 0 3 4 (37359182528975) false = box11104_13_gram77_left := by decide +kernel

private def box11104_13_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram77_run0 0 0 3 4 (37359182528975) true).map Grid.toRows)
private def box11104_13_gram77_right : Option (Grid 12) := box11104_13_gram77_rightRows.map Grid.ofRows
private theorem box11104_13_gram77_right_eq : splitChild? row11104Orientation.signs box11104_13_gram77_run0 0 0 3 4 (37359182528975) true = box11104_13_gram77_right := by decide +kernel

private def box11104_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram77_left.bind (run row11104Orientation.signs 16 0xb1837561a7b9b398976493647463716351636543814361438043904174314031))).map Grid.toRows)
private def box11104_13_gram78_run0 : Option (Grid 12) := box11104_13_gram78_run0Rows.map Grid.ofRows
private theorem box11104_13_gram78_run0_eq : (box11104_13_gram77_left.bind (run row11104Orientation.signs 16 0xb1837561a7b9b398976493647463716351636543814361438043904174314031)) = box11104_13_gram78_run0 := by decide +kernel

private theorem box11104_13_gram78_run : box11104_13_gram77_left.bind (run row11104Orientation.signs 16 0xb1837561a7b9b398976493647463716351636543814361438043904174314031) = box11104_13_gram78_run0 :=
  box11104_13_gram78_run0_eq

private def box11104_13_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram78_run0 0 0 3 6 (95742421727562) false).map Grid.toRows)
private def box11104_13_gram78_left : Option (Grid 12) := box11104_13_gram78_leftRows.map Grid.ofRows
private theorem box11104_13_gram78_left_eq : splitChild? row11104Orientation.signs box11104_13_gram78_run0 0 0 3 6 (95742421727562) false = box11104_13_gram78_left := by decide +kernel

private def box11104_13_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram78_run0 0 0 3 6 (95742421727562) true).map Grid.toRows)
private def box11104_13_gram78_right : Option (Grid 12) := box11104_13_gram78_rightRows.map Grid.ofRows
private theorem box11104_13_gram78_right_eq : splitChild? row11104Orientation.signs box11104_13_gram78_run0 0 0 3 6 (95742421727562) true = box11104_13_gram78_right := by decide +kernel

private def box11104_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram78_left.bind (run row11104Orientation.signs 32 0x21b7b1a6b2a5a254a1547263a24372b1b67132402130321054baa397b1a64276327672b1b671b571b271b1a6b2a5a164a254a154a763a243b67151702170321054bab1a642767063a6436052b671b5717251a34151702170b1a4a1547263706350436052725151702170326054bab5977063954350435062605254bab573657375b88763726371638643504372616031879054bab497a397b197a197a3766194a674b593b49384939583b48370639543914390436031a7b9b39797649364756374637163516361436043))).map Grid.toRows)
private def box11104_13_gram79_run0 : Option (Grid 12) := box11104_13_gram79_run0Rows.map Grid.ofRows
private theorem box11104_13_gram79_run0_eq : (box11104_13_gram78_left.bind (run row11104Orientation.signs 32 0x21b7b1a6b2a5a254a1547263a24372b1b67132402130321054baa397b1a64276327672b1b671b571b271b1a6b2a5a164a254a154a763a243b67151702170321054bab1a642767063a6436052b671b5717251a34151702170b1a4a1547263706350436052725151702170326054bab5977063954350435062605254bab573657375b88763726371638643504372616031879054bab497a397b197a197a3766194a674b593b49384939583b48370639543914390436031a7b9b39797649364756374637163516361436043)) = box11104_13_gram79_run0 := by decide +kernel

private def box11104_13_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram79_run0.bind (run row11104Orientation.signs 32 0x21b7b1a6b2a5a254a1547263a24372b1b67132402130321054baa397b1a64276327672b1b671b571b271b1a6b2a5a164a254a154a763a243b67151702170321054bab1a642767063a6436052b671b5717251a34151702170b1a4a1547263706350436052725151702170326054bab5977063954350435062605254bab573657375b88763726371638643))).map Grid.toRows)
private def box11104_13_gram79_run32 : Option (Grid 12) := box11104_13_gram79_run32Rows.map Grid.ofRows
private theorem box11104_13_gram79_run32_eq : (box11104_13_gram79_run0.bind (run row11104Orientation.signs 32 0x21b7b1a6b2a5a254a1547263a24372b1b67132402130321054baa397b1a64276327672b1b671b571b271b1a6b2a5a164a254a154a763a243b67151702170321054bab1a642767063a6436052b671b5717251a34151702170b1a4a1547263706350436052725151702170326054bab5977063954350435062605254bab573657375b88763726371638643)) = box11104_13_gram79_run32 := by decide +kernel

private def box11104_13_gram79_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram79_run32.bind (run row11104Orientation.signs 32 0x21b7b1a6b2a5a254a1547263a24372b1b67132402130321054baa397b1a64276327672b1b671b571b271b1a6b2a5a164a254a154a763a243b67151702170321054bab1a642767063a643))).map Grid.toRows)
private def box11104_13_gram79_run64 : Option (Grid 12) := box11104_13_gram79_run64Rows.map Grid.ofRows
private theorem box11104_13_gram79_run64_eq : (box11104_13_gram79_run32.bind (run row11104Orientation.signs 32 0x21b7b1a6b2a5a254a1547263a24372b1b67132402130321054baa397b1a64276327672b1b671b571b271b1a6b2a5a164a254a154a763a243b67151702170321054bab1a642767063a643)) = box11104_13_gram79_run64 := by decide +kernel

private def box11104_13_gram79_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram79_run64.bind (run row11104Orientation.signs 5 0x21b7b1a6b2a5a254a154))).map Grid.toRows)
private def box11104_13_gram79_run96 : Option (Grid 12) := box11104_13_gram79_run96Rows.map Grid.ofRows
private theorem box11104_13_gram79_run96_eq : (box11104_13_gram79_run64.bind (run row11104Orientation.signs 5 0x21b7b1a6b2a5a254a154)) = box11104_13_gram79_run96 := by decide +kernel

private theorem box11104_13_gram79_run : box11104_13_gram78_left.bind (run row11104Orientation.signs 101 0x21b7b1a6b2a5a254a1547263a24372b1b67132402130321054baa397b1a64276327672b1b671b571b271b1a6b2a5a164a254a154a763a243b67151702170321054bab1a642767063a6436052b671b5717251a34151702170b1a4a1547263706350436052725151702170326054bab5977063954350435062605254bab573657375b88763726371638643504372616031879054bab497a397b197a197a3766194a674b593b49384939583b48370639543914390436031a7b9b39797649364756374637163516361436043) = box11104_13_gram79_run96 :=
  run_from_eq row11104Orientation.signs 32 69 0x21b7b1a6b2a5a254a1547263a24372b1b67132402130321054baa397b1a64276327672b1b671b571b271b1a6b2a5a164a254a154a763a243b67151702170321054bab1a642767063a6436052b671b5717251a34151702170b1a4a1547263706350436052725151702170326054bab5977063954350435062605254bab573657375b88763726371638643504372616031879054bab497a397b197a197a3766194a674b593b49384939583b48370639543914390436031a7b9b39797649364756374637163516361436043 box11104_13_gram79_run0_eq (run_from_eq row11104Orientation.signs 32 37 0x21b7b1a6b2a5a254a1547263a24372b1b67132402130321054baa397b1a64276327672b1b671b571b271b1a6b2a5a164a254a154a763a243b67151702170321054bab1a642767063a6436052b671b5717251a34151702170b1a4a1547263706350436052725151702170326054bab5977063954350435062605254bab573657375b88763726371638643 box11104_13_gram79_run32_eq (run_from_eq row11104Orientation.signs 32 5 0x21b7b1a6b2a5a254a1547263a24372b1b67132402130321054baa397b1a64276327672b1b671b571b271b1a6b2a5a164a254a154a763a243b67151702170321054bab1a642767063a643 box11104_13_gram79_run64_eq (box11104_13_gram79_run96_eq)))

def box11104_13_gram79 : Tree 12 := .close 101 0x21b7b1a6b2a5a254a1547263a24372b1b67132402130321054baa397b1a64276327672b1b671b571b271b1a6b2a5a164a254a154a763a243b67151702170321054bab1a642767063a6436052b671b5717251a34151702170b1a4a1547263706350436052725151702170326054bab5977063954350435062605254bab573657375b88763726371638643504372616031879054bab497a397b197a197a3766194a674b593b49384939583b48370639543914390436031a7b9b39797649364756374637163516361436043
private theorem box11104_13_gram79_checked : box11104_13_gram79.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram78_left = true :=
  Tree.checkToFrom_close_eq box11104_13_gram79_run (by decide +kernel)

private def box11104_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram78_right.bind (run row11104Orientation.signs 32 0x715371b251b2b1a2b1725362b15275b172b1b271a2717261725121703210b197b2858265b1a4a1645164a254a15465737563726371637063a64365438243605265717251a341517021703260b4505340613054ba53b8b0975164a154b573657375637263706340635043516250626052321054ba53b83265b573657351435043217054ba75b88793b5938763726371638643954372618790321054bab0a9b497a397a0976194b593b49384939583b4839543914390432170a7b9b398b397a376a67497649364756374637263706365436043))).map Grid.toRows)
private def box11104_13_gram80_run0 : Option (Grid 12) := box11104_13_gram80_run0Rows.map Grid.ofRows
private theorem box11104_13_gram80_run0_eq : (box11104_13_gram78_right.bind (run row11104Orientation.signs 32 0x715371b251b2b1a2b1725362b15275b172b1b271a2717261725121703210b197b2858265b1a4a1645164a254a15465737563726371637063a64365438243605265717251a341517021703260b4505340613054ba53b8b0975164a154b573657375637263706340635043516250626052321054ba53b83265b573657351435043217054ba75b88793b5938763726371638643954372618790321054bab0a9b497a397a0976194b593b49384939583b4839543914390432170a7b9b398b397a376a67497649364756374637263706365436043)) = box11104_13_gram80_run0 := by decide +kernel

private def box11104_13_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram80_run0.bind (run row11104Orientation.signs 32 0x715371b251b2b1a2b1725362b15275b172b1b271a2717261725121703210b197b2858265b1a4a1645164a254a15465737563726371637063a64365438243605265717251a341517021703260b4505340613054ba53b8b0975164a154b573657375637263706340635043516250626052321054ba53b83265b573657351435043217054ba75b88793b5938763726371638643))).map Grid.toRows)
private def box11104_13_gram80_run32 : Option (Grid 12) := box11104_13_gram80_run32Rows.map Grid.ofRows
private theorem box11104_13_gram80_run32_eq : (box11104_13_gram80_run0.bind (run row11104Orientation.signs 32 0x715371b251b2b1a2b1725362b15275b172b1b271a2717261725121703210b197b2858265b1a4a1645164a254a15465737563726371637063a64365438243605265717251a341517021703260b4505340613054ba53b8b0975164a154b573657375637263706340635043516250626052321054ba53b83265b573657351435043217054ba75b88793b5938763726371638643)) = box11104_13_gram80_run32 := by decide +kernel

private def box11104_13_gram80_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram80_run32.bind (run row11104Orientation.signs 32 0x715371b251b2b1a2b1725362b15275b172b1b271a2717261725121703210b197b2858265b1a4a1645164a254a15465737563726371637063a64365438243605265717251a341517021703260b45053406130))).map Grid.toRows)
private def box11104_13_gram80_run64 : Option (Grid 12) := box11104_13_gram80_run64Rows.map Grid.ofRows
private theorem box11104_13_gram80_run64_eq : (box11104_13_gram80_run32.bind (run row11104Orientation.signs 32 0x715371b251b2b1a2b1725362b15275b172b1b271a2717261725121703210b197b2858265b1a4a1645164a254a15465737563726371637063a64365438243605265717251a341517021703260b45053406130)) = box11104_13_gram80_run64 := by decide +kernel

private def box11104_13_gram80_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram80_run64.bind (run row11104Orientation.signs 9 0x715371b251b2b1a2b1725362b15275b172b1))).map Grid.toRows)
private def box11104_13_gram80_run96 : Option (Grid 12) := box11104_13_gram80_run96Rows.map Grid.ofRows
private theorem box11104_13_gram80_run96_eq : (box11104_13_gram80_run64.bind (run row11104Orientation.signs 9 0x715371b251b2b1a2b1725362b15275b172b1)) = box11104_13_gram80_run96 := by decide +kernel

private theorem box11104_13_gram80_run : box11104_13_gram78_right.bind (run row11104Orientation.signs 105 0x715371b251b2b1a2b1725362b15275b172b1b271a2717261725121703210b197b2858265b1a4a1645164a254a15465737563726371637063a64365438243605265717251a341517021703260b4505340613054ba53b8b0975164a154b573657375637263706340635043516250626052321054ba53b83265b573657351435043217054ba75b88793b5938763726371638643954372618790321054bab0a9b497a397a0976194b593b49384939583b4839543914390432170a7b9b398b397a376a67497649364756374637263706365436043) = box11104_13_gram80_run96 :=
  run_from_eq row11104Orientation.signs 32 73 0x715371b251b2b1a2b1725362b15275b172b1b271a2717261725121703210b197b2858265b1a4a1645164a254a15465737563726371637063a64365438243605265717251a341517021703260b4505340613054ba53b8b0975164a154b573657375637263706340635043516250626052321054ba53b83265b573657351435043217054ba75b88793b5938763726371638643954372618790321054bab0a9b497a397a0976194b593b49384939583b4839543914390432170a7b9b398b397a376a67497649364756374637263706365436043 box11104_13_gram80_run0_eq (run_from_eq row11104Orientation.signs 32 41 0x715371b251b2b1a2b1725362b15275b172b1b271a2717261725121703210b197b2858265b1a4a1645164a254a15465737563726371637063a64365438243605265717251a341517021703260b4505340613054ba53b8b0975164a154b573657375637263706340635043516250626052321054ba53b83265b573657351435043217054ba75b88793b5938763726371638643 box11104_13_gram80_run32_eq (run_from_eq row11104Orientation.signs 32 9 0x715371b251b2b1a2b1725362b15275b172b1b271a2717261725121703210b197b2858265b1a4a1645164a254a15465737563726371637063a64365438243605265717251a341517021703260b45053406130 box11104_13_gram80_run64_eq (box11104_13_gram80_run96_eq)))

def box11104_13_gram80 : Tree 12 := .close 105 0x715371b251b2b1a2b1725362b15275b172b1b271a2717261725121703210b197b2858265b1a4a1645164a254a15465737563726371637063a64365438243605265717251a341517021703260b4505340613054ba53b8b0975164a154b573657375637263706340635043516250626052321054ba53b83265b573657351435043217054ba75b88793b5938763726371638643954372618790321054bab0a9b497a397a0976194b593b49384939583b4839543914390432170a7b9b398b397a376a67497649364756374637263706365436043
private theorem box11104_13_gram80_checked : box11104_13_gram80.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram78_right = true :=
  Tree.checkToFrom_close_eq box11104_13_gram80_run (by decide +kernel)

def box11104_13_gram78 : Tree 12 := .split 16 0xb1837561a7b9b398976493647463716351636543814361438043904174314031 3 6 (95742421727562) box11104_13_gram79 box11104_13_gram80
private theorem box11104_13_gram78_checked : box11104_13_gram78.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram77_left = true :=
  Tree.checkToFrom_split_eq box11104_13_gram78_run box11104_13_gram78_left_eq box11104_13_gram78_right_eq box11104_13_gram79_checked box11104_13_gram80_checked

private def box11104_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram77_right.bind (run row11104Orientation.signs 32 0xb372b34232b7b2a5a254a24354ba72b9b285a375b483b573b432a341849075b8a376b285a674b573b56387538243804375baa7b9b397b29797649264b59384939583b673b273756374637263426392439043906265325432756132407430b39893647063614360434031))).map Grid.toRows)
private def box11104_13_gram81_run0 : Option (Grid 12) := box11104_13_gram81_run0Rows.map Grid.ofRows
private theorem box11104_13_gram81_run0_eq : (box11104_13_gram77_right.bind (run row11104Orientation.signs 32 0xb372b34232b7b2a5a254a24354ba72b9b285a375b483b573b432a341849075b8a376b285a674b573b56387538243804375baa7b9b397b29797649264b59384939583b673b273756374637263426392439043906265325432756132407430b39893647063614360434031)) = box11104_13_gram81_run0 := by decide +kernel

private def box11104_13_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram81_run0.bind (run row11104Orientation.signs 21 0xb372b34232b7b2a5a254a24354ba72b9b285a375b483b573b432a341849075b8a376b285a674b573b563))).map Grid.toRows)
private def box11104_13_gram81_run32 : Option (Grid 12) := box11104_13_gram81_run32Rows.map Grid.ofRows
private theorem box11104_13_gram81_run32_eq : (box11104_13_gram81_run0.bind (run row11104Orientation.signs 21 0xb372b34232b7b2a5a254a24354ba72b9b285a375b483b573b432a341849075b8a376b285a674b573b563)) = box11104_13_gram81_run32 := by decide +kernel

private theorem box11104_13_gram81_run : box11104_13_gram77_right.bind (run row11104Orientation.signs 53 0xb372b34232b7b2a5a254a24354ba72b9b285a375b483b573b432a341849075b8a376b285a674b573b56387538243804375baa7b9b397b29797649264b59384939583b673b273756374637263426392439043906265325432756132407430b39893647063614360434031) = box11104_13_gram81_run32 :=
  run_from_eq row11104Orientation.signs 32 21 0xb372b34232b7b2a5a254a24354ba72b9b285a375b483b573b432a341849075b8a376b285a674b573b56387538243804375baa7b9b397b29797649264b59384939583b673b273756374637263426392439043906265325432756132407430b39893647063614360434031 box11104_13_gram81_run0_eq (box11104_13_gram81_run32_eq)

def box11104_13_gram81 : Tree 12 := .close 53 0xb372b34232b7b2a5a254a24354ba72b9b285a375b483b573b432a341849075b8a376b285a674b573b56387538243804375baa7b9b397b29797649264b59384939583b673b273756374637263426392439043906265325432756132407430b39893647063614360434031
private theorem box11104_13_gram81_checked : box11104_13_gram81.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram77_right = true :=
  Tree.checkToFrom_close_eq box11104_13_gram81_run (by decide +kernel)

def box11104_13_gram77 : Tree 12 := .split 3 0x756272637163 3 4 (37359182528975) box11104_13_gram78 box11104_13_gram81
private theorem box11104_13_gram77_checked : box11104_13_gram77.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram76_left = true :=
  Tree.checkToFrom_split_eq box11104_13_gram77_run box11104_13_gram77_left_eq box11104_13_gram77_right_eq box11104_13_gram78_checked box11104_13_gram81_checked

private def box11104_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram76_right.bind (run row11104Orientation.signs 22 0x75b8b573a7b975b897647463875374537563756175bab59395437562b3989364876354637263716351636543))).map Grid.toRows)
private def box11104_13_gram82_run0 : Option (Grid 12) := box11104_13_gram82_run0Rows.map Grid.ofRows
private theorem box11104_13_gram82_run0_eq : (box11104_13_gram76_right.bind (run row11104Orientation.signs 22 0x75b8b573a7b975b897647463875374537563756175bab59395437562b3989364876354637263716351636543)) = box11104_13_gram82_run0 := by decide +kernel

private theorem box11104_13_gram82_run : box11104_13_gram76_right.bind (run row11104Orientation.signs 22 0x75b8b573a7b975b897647463875374537563756175bab59395437562b3989364876354637263716351636543) = box11104_13_gram82_run0 :=
  box11104_13_gram82_run0_eq

private def box11104_13_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram82_run0 0 0 3 4 (37359182528975) false).map Grid.toRows)
private def box11104_13_gram82_left : Option (Grid 12) := box11104_13_gram82_leftRows.map Grid.ofRows
private theorem box11104_13_gram82_left_eq : splitChild? row11104Orientation.signs box11104_13_gram82_run0 0 0 3 4 (37359182528975) false = box11104_13_gram82_left := by decide +kernel

private def box11104_13_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram82_run0 0 0 3 4 (37359182528975) true).map Grid.toRows)
private def box11104_13_gram82_right : Option (Grid 12) := box11104_13_gram82_rightRows.map Grid.ofRows
private theorem box11104_13_gram82_right_eq : splitChild? row11104Orientation.signs box11104_13_gram82_run0 0 0 3 4 (37359182528975) true = box11104_13_gram82_right := by decide +kernel

private def box11104_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram82_left.bind (run row11104Orientation.signs 25 0x217075b872638753756353b8b573756375b853b8b573875372613240b398b397976493647563746370636543614360434031))).map Grid.toRows)
private def box11104_13_gram83_run0 : Option (Grid 12) := box11104_13_gram83_run0Rows.map Grid.ofRows
private theorem box11104_13_gram83_run0_eq : (box11104_13_gram82_left.bind (run row11104Orientation.signs 25 0x217075b872638753756353b8b573756375b853b8b573875372613240b398b397976493647563746370636543614360434031)) = box11104_13_gram83_run0 := by decide +kernel

private theorem box11104_13_gram83_run : box11104_13_gram82_left.bind (run row11104Orientation.signs 25 0x217075b872638753756353b8b573756375b853b8b573875372613240b398b397976493647563746370636543614360434031) = box11104_13_gram83_run0 :=
  box11104_13_gram83_run0_eq

private def box11104_13_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram83_run0 0 0 3 6 (106213210900676) false).map Grid.toRows)
private def box11104_13_gram83_left : Option (Grid 12) := box11104_13_gram83_leftRows.map Grid.ofRows
private theorem box11104_13_gram83_left_eq : splitChild? row11104Orientation.signs box11104_13_gram83_run0 0 0 3 6 (106213210900676) false = box11104_13_gram83_left := by decide +kernel

private def box11104_13_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram83_run0 0 0 3 6 (106213210900676) true).map Grid.toRows)
private def box11104_13_gram83_right : Option (Grid 12) := box11104_13_gram83_rightRows.map Grid.ofRows
private theorem box11104_13_gram83_right_eq : splitChild? row11104Orientation.signs box11104_13_gram83_run0 0 0 3 6 (106213210900676) true = box11104_13_gram83_right := by decide +kernel

private def box11104_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram83_left.bind (run row11104Orientation.signs 26 0x5043506254ba53b8b386b476b376b685b483b5736573864375b887938493b673875353b8b39797649364b5738763756374636043))).map Grid.toRows)
private def box11104_13_gram84_run0 : Option (Grid 12) := box11104_13_gram84_run0Rows.map Grid.ofRows
private theorem box11104_13_gram84_run0_eq : (box11104_13_gram83_left.bind (run row11104Orientation.signs 26 0x5043506254ba53b8b386b476b376b685b483b5736573864375b887938493b673875353b8b39797649364b5738763756374636043)) = box11104_13_gram84_run0 := by decide +kernel

private theorem box11104_13_gram84_run : box11104_13_gram83_left.bind (run row11104Orientation.signs 26 0x5043506254ba53b8b386b476b376b685b483b5736573864375b887938493b673875353b8b39797649364b5738763756374636043) = box11104_13_gram84_run0 :=
  box11104_13_gram84_run0_eq

def box11104_13_gram84 : Tree 12 := .close 26 0x5043506254ba53b8b386b476b376b685b483b5736573864375b887938493b673875353b8b39797649364b5738763756374636043
private theorem box11104_13_gram84_checked : box11104_13_gram84.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram83_left = true :=
  Tree.checkToFrom_close_eq box11104_13_gram84_run (by decide +kernel)

private def box11104_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram83_right.bind (run row11104Orientation.signs 25 0x326553646573321075b853b7879375638753217053b8b398b39797649364b573876375637463726370636543604332613210))).map Grid.toRows)
private def box11104_13_gram85_run0 : Option (Grid 12) := box11104_13_gram85_run0Rows.map Grid.ofRows
private theorem box11104_13_gram85_run0_eq : (box11104_13_gram83_right.bind (run row11104Orientation.signs 25 0x326553646573321075b853b7879375638753217053b8b398b39797649364b573876375637463726370636543604332613210)) = box11104_13_gram85_run0 := by decide +kernel

private theorem box11104_13_gram85_run : box11104_13_gram83_right.bind (run row11104Orientation.signs 25 0x326553646573321075b853b7879375638753217053b8b398b39797649364b573876375637463726370636543604332613210) = box11104_13_gram85_run0 :=
  box11104_13_gram85_run0_eq

def box11104_13_gram85 : Tree 12 := .close 25 0x326553646573321075b853b7879375638753217053b8b398b39797649364b573876375637463726370636543604332613210
private theorem box11104_13_gram85_checked : box11104_13_gram85.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram83_right = true :=
  Tree.checkToFrom_close_eq box11104_13_gram85_run (by decide +kernel)

def box11104_13_gram83 : Tree 12 := .split 25 0x217075b872638753756353b8b573756375b853b8b573875372613240b398b397976493647563746370636543614360434031 3 6 (106213210900676) box11104_13_gram84 box11104_13_gram85
private theorem box11104_13_gram83_checked : box11104_13_gram83.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram82_left = true :=
  Tree.checkToFrom_split_eq box11104_13_gram83_run box11104_13_gram83_left_eq box11104_13_gram83_right_eq box11104_13_gram84_checked box11104_13_gram85_checked

private def box11104_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram82_right.bind (run row11104Orientation.signs 25 0x637575a454a3756365325432a3413240a7b9a3b953b8b398b397a197a376a674976493643264b57375637463654391434031))).map Grid.toRows)
private def box11104_13_gram86_run0 : Option (Grid 12) := box11104_13_gram86_run0Rows.map Grid.ofRows
private theorem box11104_13_gram86_run0_eq : (box11104_13_gram82_right.bind (run row11104Orientation.signs 25 0x637575a454a3756365325432a3413240a7b9a3b953b8b398b397a197a376a674976493643264b57375637463654391434031)) = box11104_13_gram86_run0 := by decide +kernel

private theorem box11104_13_gram86_run : box11104_13_gram82_right.bind (run row11104Orientation.signs 25 0x637575a454a3756365325432a3413240a7b9a3b953b8b398b397a197a376a674976493643264b57375637463654391434031) = box11104_13_gram86_run0 :=
  box11104_13_gram86_run0_eq

def box11104_13_gram86 : Tree 12 := .close 25 0x637575a454a3756365325432a3413240a7b9a3b953b8b398b397a197a376a674976493643264b57375637463654391434031
private theorem box11104_13_gram86_checked : box11104_13_gram86.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram82_right = true :=
  Tree.checkToFrom_close_eq box11104_13_gram86_run (by decide +kernel)

def box11104_13_gram82 : Tree 12 := .split 22 0x75b8b573a7b975b897647463875374537563756175bab59395437562b3989364876354637263716351636543 3 4 (37359182528975) box11104_13_gram83 box11104_13_gram86
private theorem box11104_13_gram82_checked : box11104_13_gram82.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram76_right = true :=
  Tree.checkToFrom_split_eq box11104_13_gram82_run box11104_13_gram82_left_eq box11104_13_gram82_right_eq box11104_13_gram83_checked box11104_13_gram86_checked

def box11104_13_gram76 : Tree 12 := .split 3 0x324065434031 3 6 (100977816314119) box11104_13_gram77 box11104_13_gram82
private theorem box11104_13_gram76_checked : box11104_13_gram76.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram75_left = true :=
  Tree.checkToFrom_split_eq box11104_13_gram76_run box11104_13_gram76_left_eq box11104_13_gram76_right_eq box11104_13_gram77_checked box11104_13_gram82_checked

private def box11104_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram75_right.bind (run row11104Orientation.signs 32 0x8043b490849075b88753b540b097b0737563706390626042743254326032752132405140b0989264b593b483b273726342632163924390435043756265323240b3989364846354637263654390414031))).map Grid.toRows)
private def box11104_13_gram87_run0 : Option (Grid 12) := box11104_13_gram87_run0Rows.map Grid.ofRows
private theorem box11104_13_gram87_run0_eq : (box11104_13_gram75_right.bind (run row11104Orientation.signs 32 0x8043b490849075b88753b540b097b0737563706390626042743254326032752132405140b0989264b593b483b273726342632163924390435043756265323240b3989364846354637263654390414031)) = box11104_13_gram87_run0 := by decide +kernel

private def box11104_13_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram87_run0.bind (run row11104Orientation.signs 8 0x8043b490849075b88753b540b097b073))).map Grid.toRows)
private def box11104_13_gram87_run32 : Option (Grid 12) := box11104_13_gram87_run32Rows.map Grid.ofRows
private theorem box11104_13_gram87_run32_eq : (box11104_13_gram87_run0.bind (run row11104Orientation.signs 8 0x8043b490849075b88753b540b097b073)) = box11104_13_gram87_run32 := by decide +kernel

private theorem box11104_13_gram87_run : box11104_13_gram75_right.bind (run row11104Orientation.signs 40 0x8043b490849075b88753b540b097b0737563706390626042743254326032752132405140b0989264b593b483b273726342632163924390435043756265323240b3989364846354637263654390414031) = box11104_13_gram87_run32 :=
  run_from_eq row11104Orientation.signs 32 8 0x8043b490849075b88753b540b097b0737563706390626042743254326032752132405140b0989264b593b483b273726342632163924390435043756265323240b3989364846354637263654390414031 box11104_13_gram87_run0_eq (box11104_13_gram87_run32_eq)

private def box11104_13_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram87_run32 0 0 3 6 (100977816314119) false).map Grid.toRows)
private def box11104_13_gram87_left : Option (Grid 12) := box11104_13_gram87_leftRows.map Grid.ofRows
private theorem box11104_13_gram87_left_eq : splitChild? row11104Orientation.signs box11104_13_gram87_run32 0 0 3 6 (100977816314119) false = box11104_13_gram87_left := by decide +kernel

private def box11104_13_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram87_run32 0 0 3 6 (100977816314119) true).map Grid.toRows)
private def box11104_13_gram87_right : Option (Grid 12) := box11104_13_gram87_rightRows.map Grid.ofRows
private theorem box11104_13_gram87_right_eq : splitChild? row11104Orientation.signs box11104_13_gram87_run32 0 0 3 6 (100977816314119) true = box11104_13_gram87_right := by decide +kernel

private def box11104_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram87_left.bind (run row11104Orientation.signs 32 0x724374b243b2b472b372436272b932b7b386b4a5b2a5b68554a3b5737563a2538643a24365325432b490849075b8b297b097b386b3765376b685a375b5738753864380439062a3418490a34075b8a197a0979264b57375637263426370638753804390626532603184903240a7b975b897649264b67387637563746342637163914361438043604393629062653260318490))).map Grid.toRows)
private def box11104_13_gram88_run0 : Option (Grid 12) := box11104_13_gram88_run0Rows.map Grid.ofRows
private theorem box11104_13_gram88_run0_eq : (box11104_13_gram87_left.bind (run row11104Orientation.signs 32 0x724374b243b2b472b372436272b932b7b386b4a5b2a5b68554a3b5737563a2538643a24365325432b490849075b8b297b097b386b3765376b685a375b5738753864380439062a3418490a34075b8a197a0979264b57375637263426370638753804390626532603184903240a7b975b897649264b67387637563746342637163914361438043604393629062653260318490)) = box11104_13_gram88_run0 := by decide +kernel

private def box11104_13_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram88_run0.bind (run row11104Orientation.signs 32 0x724374b243b2b472b372436272b932b7b386b4a5b2a5b68554a3b5737563a2538643a24365325432b490849075b8b297b097b386b3765376b685a375b5738753864380439062a3418490a34075b8a197a097))).map Grid.toRows)
private def box11104_13_gram88_run32 : Option (Grid 12) := box11104_13_gram88_run32Rows.map Grid.ofRows
private theorem box11104_13_gram88_run32_eq : (box11104_13_gram88_run0.bind (run row11104Orientation.signs 32 0x724374b243b2b472b372436272b932b7b386b4a5b2a5b68554a3b5737563a2538643a24365325432b490849075b8b297b097b386b3765376b685a375b5738753864380439062a3418490a34075b8a197a097)) = box11104_13_gram88_run32 := by decide +kernel

private def box11104_13_gram88_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram88_run32.bind (run row11104Orientation.signs 9 0x724374b243b2b472b372436272b932b7b386))).map Grid.toRows)
private def box11104_13_gram88_run64 : Option (Grid 12) := box11104_13_gram88_run64Rows.map Grid.ofRows
private theorem box11104_13_gram88_run64_eq : (box11104_13_gram88_run32.bind (run row11104Orientation.signs 9 0x724374b243b2b472b372436272b932b7b386)) = box11104_13_gram88_run64 := by decide +kernel

private theorem box11104_13_gram88_run : box11104_13_gram87_left.bind (run row11104Orientation.signs 73 0x724374b243b2b472b372436272b932b7b386b4a5b2a5b68554a3b5737563a2538643a24365325432b490849075b8b297b097b386b3765376b685a375b5738753864380439062a3418490a34075b8a197a0979264b57375637263426370638753804390626532603184903240a7b975b897649264b67387637563746342637163914361438043604393629062653260318490) = box11104_13_gram88_run64 :=
  run_from_eq row11104Orientation.signs 32 41 0x724374b243b2b472b372436272b932b7b386b4a5b2a5b68554a3b5737563a2538643a24365325432b490849075b8b297b097b386b3765376b685a375b5738753864380439062a3418490a34075b8a197a0979264b57375637263426370638753804390626532603184903240a7b975b897649264b67387637563746342637163914361438043604393629062653260318490 box11104_13_gram88_run0_eq (run_from_eq row11104Orientation.signs 32 9 0x724374b243b2b472b372436272b932b7b386b4a5b2a5b68554a3b5737563a2538643a24365325432b490849075b8b297b097b386b3765376b685a375b5738753864380439062a3418490a34075b8a197a097 box11104_13_gram88_run32_eq (box11104_13_gram88_run64_eq))

def box11104_13_gram88 : Tree 12 := .close 73 0x724374b243b2b472b372436272b932b7b386b4a5b2a5b68554a3b5737563a2538643a24365325432b490849075b8b297b097b386b3765376b685a375b5738753864380439062a3418490a34075b8a197a0979264b57375637263426370638753804390626532603184903240a7b975b897649264b67387637563746342637163914361438043604393629062653260318490
private theorem box11104_13_gram88_checked : box11104_13_gram88.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram87_left = true :=
  Tree.checkToFrom_close_eq box11104_13_gram88_run (by decide +kernel)

private def box11104_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram87_right.bind (run row11104Orientation.signs 32 0x21b7b176b685b285b673b57372638643824321434362b14271328490213075b8b398b297b285b574976493643264b483b1838763756384637463546372634263816382438143804390626532603260318490))).map Grid.toRows)
private def box11104_13_gram89_run0 : Option (Grid 12) := box11104_13_gram89_run0Rows.map Grid.ofRows
private theorem box11104_13_gram89_run0_eq : (box11104_13_gram87_right.bind (run row11104Orientation.signs 32 0x21b7b176b685b285b673b57372638643824321434362b14271328490213075b8b398b297b285b574976493643264b483b1838763756384637463546372634263816382438143804390626532603260318490)) = box11104_13_gram89_run0 := by decide +kernel

private def box11104_13_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram89_run0.bind (run row11104Orientation.signs 9 0x21b7b176b685b285b673b573726386438243))).map Grid.toRows)
private def box11104_13_gram89_run32 : Option (Grid 12) := box11104_13_gram89_run32Rows.map Grid.ofRows
private theorem box11104_13_gram89_run32_eq : (box11104_13_gram89_run0.bind (run row11104Orientation.signs 9 0x21b7b176b685b285b673b573726386438243)) = box11104_13_gram89_run32 := by decide +kernel

private theorem box11104_13_gram89_run : box11104_13_gram87_right.bind (run row11104Orientation.signs 41 0x21b7b176b685b285b673b57372638643824321434362b14271328490213075b8b398b297b285b574976493643264b483b1838763756384637463546372634263816382438143804390626532603260318490) = box11104_13_gram89_run32 :=
  run_from_eq row11104Orientation.signs 32 9 0x21b7b176b685b285b673b57372638643824321434362b14271328490213075b8b398b297b285b574976493643264b483b1838763756384637463546372634263816382438143804390626532603260318490 box11104_13_gram89_run0_eq (box11104_13_gram89_run32_eq)

def box11104_13_gram89 : Tree 12 := .close 41 0x21b7b176b685b285b673b57372638643824321434362b14271328490213075b8b398b297b285b574976493643264b483b1838763756384637463546372634263816382438143804390626532603260318490
private theorem box11104_13_gram89_checked : box11104_13_gram89.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram87_right = true :=
  Tree.checkToFrom_close_eq box11104_13_gram89_run (by decide +kernel)

def box11104_13_gram87 : Tree 12 := .split 40 0x8043b490849075b88753b540b097b0737563706390626042743254326032752132405140b0989264b593b483b273726342632163924390435043756265323240b3989364846354637263654390414031 3 6 (100977816314119) box11104_13_gram88 box11104_13_gram89
private theorem box11104_13_gram87_checked : box11104_13_gram87.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram75_right = true :=
  Tree.checkToFrom_split_eq box11104_13_gram87_run box11104_13_gram87_left_eq box11104_13_gram87_right_eq box11104_13_gram88_checked box11104_13_gram89_checked

def box11104_13_gram75 : Tree 12 := .split 2 0x87635163 3 4 (47036072955622) box11104_13_gram76 box11104_13_gram87
theorem box11104_13_gram75_checked : box11104_13_gram75.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram51_right = true :=
  Tree.checkToFrom_split_eq box11104_13_gram75_run box11104_13_gram75_left_eq box11104_13_gram75_right_eq box11104_13_gram76_checked box11104_13_gram87_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
