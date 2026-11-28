module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.Bounds

/-! # Gram checks for row 36647 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_6_gram154_run : box36647_6_gram116_right.bind (run row36647Orientation.signs 0 0x0) = box36647_6_gram116_right :=
  run_from_zero row36647Orientation.signs 0 box36647_6_gram116_right

private def box36647_6_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram116_right 0 0 4 6 (-120908491555489) false).map Grid.toRows)
private def box36647_6_gram154_left : Option (Grid 11) := box36647_6_gram154_leftRows.map Grid.ofRows
private theorem box36647_6_gram154_left_eq : splitChild? row36647Orientation.signs box36647_6_gram116_right 0 0 4 6 (-120908491555489) false = box36647_6_gram154_left := by decide +kernel

private def box36647_6_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram116_right 0 0 4 6 (-120908491555489) true).map Grid.toRows)
private def box36647_6_gram154_right : Option (Grid 11) := box36647_6_gram154_rightRows.map Grid.ofRows
private theorem box36647_6_gram154_right_eq : splitChild? row36647Orientation.signs box36647_6_gram116_right 0 0 4 6 (-120908491555489) true = box36647_6_gram154_right := by decide +kernel

private def box36647_6_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram154_left.bind (run row36647Orientation.signs 8 0x21a661949154615221a6619498649564))).map Grid.toRows)
private def box36647_6_gram155_run0 : Option (Grid 11) := box36647_6_gram155_run0Rows.map Grid.ofRows
private theorem box36647_6_gram155_run0_eq : (box36647_6_gram154_left.bind (run row36647Orientation.signs 8 0x21a661949154615221a6619498649564)) = box36647_6_gram155_run0 := by decide +kernel

private theorem box36647_6_gram155_run : box36647_6_gram154_left.bind (run row36647Orientation.signs 8 0x21a661949154615221a6619498649564) = box36647_6_gram155_run0 :=
  box36647_6_gram155_run0_eq

private def box36647_6_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram155_run0 0 0 5 6 (120908491555488) false).map Grid.toRows)
private def box36647_6_gram155_left : Option (Grid 11) := box36647_6_gram155_leftRows.map Grid.ofRows
private theorem box36647_6_gram155_left_eq : splitChild? row36647Orientation.signs box36647_6_gram155_run0 0 0 5 6 (120908491555488) false = box36647_6_gram155_left := by decide +kernel

private def box36647_6_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram155_run0 0 0 5 6 (120908491555488) true).map Grid.toRows)
private def box36647_6_gram155_right : Option (Grid 11) := box36647_6_gram155_rightRows.map Grid.ofRows
private theorem box36647_6_gram155_right_eq : splitChild? row36647Orientation.signs box36647_6_gram155_run0 0 0 5 6 (120908491555488) true = box36647_6_gram155_right := by decide +kernel

private def box36647_6_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram155_left.bind (run row36647Orientation.signs 8 0x20979286986472547083807387927492869082909260821042106098908682a59864605286a18061506140619041604185608160806540655062605286a15061604140658164605286a1546150615021a165216581946194916491546152216595646152))).map Grid.toRows)
private def box36647_6_gram156_run0 : Option (Grid 11) := box36647_6_gram156_run0Rows.map Grid.ofRows
private theorem box36647_6_gram156_run0_eq : (box36647_6_gram155_left.bind (run row36647Orientation.signs 8 0x20979286986472547083807387927492869082909260821042106098908682a59864605286a18061506140619041604185608160806540655062605286a15061604140658164605286a1546150615021a165216581946194916491546152216595646152)) = box36647_6_gram156_run0 := by decide +kernel

private def box36647_6_gram156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram156_run0.bind (run row36647Orientation.signs 8 0x20979286986472547083807387927492869082909260821042106098908682a59864605286a18061506140619041604185608160806540655062605286a15061604140658164605286a1546150615021a1652165))).map Grid.toRows)
private def box36647_6_gram156_run8 : Option (Grid 11) := box36647_6_gram156_run8Rows.map Grid.ofRows
private theorem box36647_6_gram156_run8_eq : (box36647_6_gram156_run0.bind (run row36647Orientation.signs 8 0x20979286986472547083807387927492869082909260821042106098908682a59864605286a18061506140619041604185608160806540655062605286a15061604140658164605286a1546150615021a1652165)) = box36647_6_gram156_run8 := by decide +kernel

private def box36647_6_gram156_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram156_run8.bind (run row36647Orientation.signs 8 0x20979286986472547083807387927492869082909260821042106098908682a59864605286a18061506140619041604185608160806540655062605286a1506160414065))).map Grid.toRows)
private def box36647_6_gram156_run16 : Option (Grid 11) := box36647_6_gram156_run16Rows.map Grid.ofRows
private theorem box36647_6_gram156_run16_eq : (box36647_6_gram156_run8.bind (run row36647Orientation.signs 8 0x20979286986472547083807387927492869082909260821042106098908682a59864605286a18061506140619041604185608160806540655062605286a1506160414065)) = box36647_6_gram156_run16 := by decide +kernel

private def box36647_6_gram156_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram156_run16.bind (run row36647Orientation.signs 8 0x20979286986472547083807387927492869082909260821042106098908682a59864605286a18061506140619041604185608160))).map Grid.toRows)
private def box36647_6_gram156_run24 : Option (Grid 11) := box36647_6_gram156_run24Rows.map Grid.ofRows
private theorem box36647_6_gram156_run24_eq : (box36647_6_gram156_run16.bind (run row36647Orientation.signs 8 0x20979286986472547083807387927492869082909260821042106098908682a59864605286a18061506140619041604185608160)) = box36647_6_gram156_run24 := by decide +kernel

private def box36647_6_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram156_run24.bind (run row36647Orientation.signs 8 0x20979286986472547083807387927492869082909260821042106098908682a598646052))).map Grid.toRows)
private def box36647_6_gram156_run32 : Option (Grid 11) := box36647_6_gram156_run32Rows.map Grid.ofRows
private theorem box36647_6_gram156_run32_eq : (box36647_6_gram156_run24.bind (run row36647Orientation.signs 8 0x20979286986472547083807387927492869082909260821042106098908682a598646052)) = box36647_6_gram156_run32 := by decide +kernel

private def box36647_6_gram156_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram156_run32.bind (run row36647Orientation.signs 8 0x2097928698647254708380738792749286908290))).map Grid.toRows)
private def box36647_6_gram156_run40 : Option (Grid 11) := box36647_6_gram156_run40Rows.map Grid.ofRows
private theorem box36647_6_gram156_run40_eq : (box36647_6_gram156_run32.bind (run row36647Orientation.signs 8 0x2097928698647254708380738792749286908290)) = box36647_6_gram156_run40 := by decide +kernel

private def box36647_6_gram156_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram156_run40.bind (run row36647Orientation.signs 2 0x20979286))).map Grid.toRows)
private def box36647_6_gram156_run48 : Option (Grid 11) := box36647_6_gram156_run48Rows.map Grid.ofRows
private theorem box36647_6_gram156_run48_eq : (box36647_6_gram156_run40.bind (run row36647Orientation.signs 2 0x20979286)) = box36647_6_gram156_run48 := by decide +kernel

private theorem box36647_6_gram156_run : box36647_6_gram155_left.bind (run row36647Orientation.signs 50 0x20979286986472547083807387927492869082909260821042106098908682a59864605286a18061506140619041604185608160806540655062605286a15061604140658164605286a1546150615021a165216581946194916491546152216595646152) = box36647_6_gram156_run48 :=
  run_from_eq row36647Orientation.signs 8 42 0x20979286986472547083807387927492869082909260821042106098908682a59864605286a18061506140619041604185608160806540655062605286a15061604140658164605286a1546150615021a165216581946194916491546152216595646152 box36647_6_gram156_run0_eq (run_from_eq row36647Orientation.signs 8 34 0x20979286986472547083807387927492869082909260821042106098908682a59864605286a18061506140619041604185608160806540655062605286a15061604140658164605286a1546150615021a1652165 box36647_6_gram156_run8_eq (run_from_eq row36647Orientation.signs 8 26 0x20979286986472547083807387927492869082909260821042106098908682a59864605286a18061506140619041604185608160806540655062605286a1506160414065 box36647_6_gram156_run16_eq (run_from_eq row36647Orientation.signs 8 18 0x20979286986472547083807387927492869082909260821042106098908682a59864605286a18061506140619041604185608160 box36647_6_gram156_run24_eq (run_from_eq row36647Orientation.signs 8 10 0x20979286986472547083807387927492869082909260821042106098908682a598646052 box36647_6_gram156_run32_eq (run_from_eq row36647Orientation.signs 8 2 0x2097928698647254708380738792749286908290 box36647_6_gram156_run40_eq (box36647_6_gram156_run48_eq))))))

def box36647_6_gram156 : Tree 11 := .close 50 0x20979286986472547083807387927492869082909260821042106098908682a59864605286a18061506140619041604185608160806540655062605286a15061604140658164605286a1546150615021a165216581946194916491546152216595646152
private theorem box36647_6_gram156_checked : box36647_6_gram156.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram155_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram156_run (by decide +kernel)

private def box36647_6_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram155_right.bind (run row36647Orientation.signs 6 0x61522165615242a621a6a265))).map Grid.toRows)
private def box36647_6_gram157_run0 : Option (Grid 11) := box36647_6_gram157_run0Rows.map Grid.ofRows
private theorem box36647_6_gram157_run0_eq : (box36647_6_gram155_right.bind (run row36647Orientation.signs 6 0x61522165615242a621a6a265)) = box36647_6_gram157_run0 := by decide +kernel

private theorem box36647_6_gram157_run : box36647_6_gram155_right.bind (run row36647Orientation.signs 6 0x61522165615242a621a6a265) = box36647_6_gram157_run0 :=
  box36647_6_gram157_run0_eq

private def box36647_6_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram157_run0 0 0 4 5 (19150761106380) false).map Grid.toRows)
private def box36647_6_gram157_left : Option (Grid 11) := box36647_6_gram157_leftRows.map Grid.ofRows
private theorem box36647_6_gram157_left_eq : splitChild? row36647Orientation.signs box36647_6_gram157_run0 0 0 4 5 (19150761106380) false = box36647_6_gram157_left := by decide +kernel

private def box36647_6_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram157_run0 0 0 4 5 (19150761106380) true).map Grid.toRows)
private def box36647_6_gram157_right : Option (Grid 11) := box36647_6_gram157_rightRows.map Grid.ofRows
private theorem box36647_6_gram157_right_eq : splitChild? row36647Orientation.signs box36647_6_gram157_run0 0 0 4 5 (19150761106380) true = box36647_6_gram157_right := by decide +kernel

private def box36647_6_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram157_left.bind (run row36647Orientation.signs 8 0xa520a210a09880969086a06598649054a0625062605286a150614061904160414065a964916481646152605286a150615021a46521658194619491649154))).map Grid.toRows)
private def box36647_6_gram158_run0 : Option (Grid 11) := box36647_6_gram158_run0Rows.map Grid.ofRows
private theorem box36647_6_gram158_run0_eq : (box36647_6_gram157_left.bind (run row36647Orientation.signs 8 0xa520a210a09880969086a06598649054a0625062605286a150614061904160414065a964916481646152605286a150615021a46521658194619491649154)) = box36647_6_gram158_run0 := by decide +kernel

private def box36647_6_gram158_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram158_run0.bind (run row36647Orientation.signs 8 0xa520a210a09880969086a06598649054a0625062605286a150614061904160414065a964916481646152605286a1))).map Grid.toRows)
private def box36647_6_gram158_run8 : Option (Grid 11) := box36647_6_gram158_run8Rows.map Grid.ofRows
private theorem box36647_6_gram158_run8_eq : (box36647_6_gram158_run0.bind (run row36647Orientation.signs 8 0xa520a210a09880969086a06598649054a0625062605286a150614061904160414065a964916481646152605286a1)) = box36647_6_gram158_run8 := by decide +kernel

private def box36647_6_gram158_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram158_run8.bind (run row36647Orientation.signs 8 0xa520a210a09880969086a06598649054a0625062605286a1506140619041))).map Grid.toRows)
private def box36647_6_gram158_run16 : Option (Grid 11) := box36647_6_gram158_run16Rows.map Grid.ofRows
private theorem box36647_6_gram158_run16_eq : (box36647_6_gram158_run8.bind (run row36647Orientation.signs 8 0xa520a210a09880969086a06598649054a0625062605286a1506140619041)) = box36647_6_gram158_run16 := by decide +kernel

private def box36647_6_gram158_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram158_run16.bind (run row36647Orientation.signs 7 0xa520a210a09880969086a0659864))).map Grid.toRows)
private def box36647_6_gram158_run24 : Option (Grid 11) := box36647_6_gram158_run24Rows.map Grid.ofRows
private theorem box36647_6_gram158_run24_eq : (box36647_6_gram158_run16.bind (run row36647Orientation.signs 7 0xa520a210a09880969086a0659864)) = box36647_6_gram158_run24 := by decide +kernel

private theorem box36647_6_gram158_run : box36647_6_gram157_left.bind (run row36647Orientation.signs 31 0xa520a210a09880969086a06598649054a0625062605286a150614061904160414065a964916481646152605286a150615021a46521658194619491649154) = box36647_6_gram158_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0xa520a210a09880969086a06598649054a0625062605286a150614061904160414065a964916481646152605286a150615021a46521658194619491649154 box36647_6_gram158_run0_eq (run_from_eq row36647Orientation.signs 8 15 0xa520a210a09880969086a06598649054a0625062605286a150614061904160414065a964916481646152605286a1 box36647_6_gram158_run8_eq (run_from_eq row36647Orientation.signs 8 7 0xa520a210a09880969086a06598649054a0625062605286a1506140619041 box36647_6_gram158_run16_eq (box36647_6_gram158_run24_eq)))

def box36647_6_gram158 : Tree 11 := .close 31 0xa520a210a09880969086a06598649054a0625062605286a150614061904160414065a964916481646152605286a150615021a46521658194619491649154
private theorem box36647_6_gram158_checked : box36647_6_gram158.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram157_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram158_run (by decide +kernel)

private def box36647_6_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram157_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_6_gram159_run0 : Option (Grid 11) := box36647_6_gram159_run0Rows.map Grid.ofRows
private theorem box36647_6_gram159_run0_eq : (box36647_6_gram157_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_6_gram159_run0 := by decide +kernel

private theorem box36647_6_gram159_run : box36647_6_gram157_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_6_gram159_run0 :=
  box36647_6_gram159_run0_eq

def box36647_6_gram159 : Tree 11 := .close 2 0x65424251
private theorem box36647_6_gram159_checked : box36647_6_gram159.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram157_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram159_run (by decide +kernel)

def box36647_6_gram157 : Tree 11 := .split 6 0x61522165615242a621a6a265 4 5 (19150761106380) box36647_6_gram158 box36647_6_gram159
private theorem box36647_6_gram157_checked : box36647_6_gram157.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram155_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram157_run box36647_6_gram157_left_eq box36647_6_gram157_right_eq box36647_6_gram158_checked box36647_6_gram159_checked

def box36647_6_gram155 : Tree 11 := .split 8 0x21a661949154615221a6619498649564 5 6 (120908491555488) box36647_6_gram156 box36647_6_gram157
private theorem box36647_6_gram155_checked : box36647_6_gram155.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram154_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram155_run box36647_6_gram155_left_eq box36647_6_gram155_right_eq box36647_6_gram156_checked box36647_6_gram157_checked

private def box36647_6_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram154_right.bind (run row36647Orientation.signs 7 0x21a661949154615221a661949564))).map Grid.toRows)
private def box36647_6_gram160_run0 : Option (Grid 11) := box36647_6_gram160_run0Rows.map Grid.ofRows
private theorem box36647_6_gram160_run0_eq : (box36647_6_gram154_right.bind (run row36647Orientation.signs 7 0x21a661949154615221a661949564)) = box36647_6_gram160_run0 := by decide +kernel

private theorem box36647_6_gram160_run : box36647_6_gram154_right.bind (run row36647Orientation.signs 7 0x21a661949154615221a661949564) = box36647_6_gram160_run0 :=
  box36647_6_gram160_run0_eq

private def box36647_6_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram160_run0 0 0 5 6 (120908491555488) false).map Grid.toRows)
private def box36647_6_gram160_left : Option (Grid 11) := box36647_6_gram160_leftRows.map Grid.ofRows
private theorem box36647_6_gram160_left_eq : splitChild? row36647Orientation.signs box36647_6_gram160_run0 0 0 5 6 (120908491555488) false = box36647_6_gram160_left := by decide +kernel

private def box36647_6_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram160_run0 0 0 5 6 (120908491555488) true).map Grid.toRows)
private def box36647_6_gram160_right : Option (Grid 11) := box36647_6_gram160_rightRows.map Grid.ofRows
private theorem box36647_6_gram160_right_eq : splitChild? row36647Orientation.signs box36647_6_gram160_run0 0 0 5 6 (120908491555488) true = box36647_6_gram160_right := by decide +kernel

private def box36647_6_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram160_left.bind (run row36647Orientation.signs 8 0x60525061604140656052546150212165619491649154615221659564))).map Grid.toRows)
private def box36647_6_gram161_run0 : Option (Grid 11) := box36647_6_gram161_run0Rows.map Grid.ofRows
private theorem box36647_6_gram161_run0_eq : (box36647_6_gram160_left.bind (run row36647Orientation.signs 8 0x60525061604140656052546150212165619491649154615221659564)) = box36647_6_gram161_run0 := by decide +kernel

private def box36647_6_gram161_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram161_run0.bind (run row36647Orientation.signs 6 0x605250616041406560525461))).map Grid.toRows)
private def box36647_6_gram161_run8 : Option (Grid 11) := box36647_6_gram161_run8Rows.map Grid.ofRows
private theorem box36647_6_gram161_run8_eq : (box36647_6_gram161_run0.bind (run row36647Orientation.signs 6 0x605250616041406560525461)) = box36647_6_gram161_run8 := by decide +kernel

private theorem box36647_6_gram161_run : box36647_6_gram160_left.bind (run row36647Orientation.signs 14 0x60525061604140656052546150212165619491649154615221659564) = box36647_6_gram161_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x60525061604140656052546150212165619491649154615221659564 box36647_6_gram161_run0_eq (box36647_6_gram161_run8_eq)

def box36647_6_gram161 : Tree 11 := .close 14 0x60525061604140656052546150212165619491649154615221659564
private theorem box36647_6_gram161_checked : box36647_6_gram161.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram160_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram161_run (by decide +kernel)

private def box36647_6_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram160_right.bind (run row36647Orientation.signs 8 0x1064645260525061406160414210406561946052506191a6a964615242a6a465216550626152))).map Grid.toRows)
private def box36647_6_gram162_run0 : Option (Grid 11) := box36647_6_gram162_run0Rows.map Grid.ofRows
private theorem box36647_6_gram162_run0_eq : (box36647_6_gram160_right.bind (run row36647Orientation.signs 8 0x1064645260525061406160414210406561946052506191a6a964615242a6a465216550626152)) = box36647_6_gram162_run0 := by decide +kernel

private def box36647_6_gram162_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram162_run0.bind (run row36647Orientation.signs 8 0x10646452605250614061604142104065619460525061))).map Grid.toRows)
private def box36647_6_gram162_run8 : Option (Grid 11) := box36647_6_gram162_run8Rows.map Grid.ofRows
private theorem box36647_6_gram162_run8_eq : (box36647_6_gram162_run0.bind (run row36647Orientation.signs 8 0x10646452605250614061604142104065619460525061)) = box36647_6_gram162_run8 := by decide +kernel

private def box36647_6_gram162_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram162_run8.bind (run row36647Orientation.signs 3 0x106464526052))).map Grid.toRows)
private def box36647_6_gram162_run16 : Option (Grid 11) := box36647_6_gram162_run16Rows.map Grid.ofRows
private theorem box36647_6_gram162_run16_eq : (box36647_6_gram162_run8.bind (run row36647Orientation.signs 3 0x106464526052)) = box36647_6_gram162_run16 := by decide +kernel

private theorem box36647_6_gram162_run : box36647_6_gram160_right.bind (run row36647Orientation.signs 19 0x1064645260525061406160414210406561946052506191a6a964615242a6a465216550626152) = box36647_6_gram162_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x1064645260525061406160414210406561946052506191a6a964615242a6a465216550626152 box36647_6_gram162_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x10646452605250614061604142104065619460525061 box36647_6_gram162_run8_eq (box36647_6_gram162_run16_eq))

def box36647_6_gram162 : Tree 11 := .close 19 0x1064645260525061406160414210406561946052506191a6a964615242a6a465216550626152
private theorem box36647_6_gram162_checked : box36647_6_gram162.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram160_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram162_run (by decide +kernel)

def box36647_6_gram160 : Tree 11 := .split 7 0x21a661949154615221a661949564 5 6 (120908491555488) box36647_6_gram161 box36647_6_gram162
private theorem box36647_6_gram160_checked : box36647_6_gram160.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram154_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram160_run box36647_6_gram160_left_eq box36647_6_gram160_right_eq box36647_6_gram161_checked box36647_6_gram162_checked

def box36647_6_gram154 : Tree 11 := .split 0 0x0 4 6 (-120908491555489) box36647_6_gram155 box36647_6_gram160
theorem box36647_6_gram154_checked : box36647_6_gram154.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram116_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram154_run box36647_6_gram154_left_eq box36647_6_gram154_right_eq box36647_6_gram155_checked box36647_6_gram160_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
