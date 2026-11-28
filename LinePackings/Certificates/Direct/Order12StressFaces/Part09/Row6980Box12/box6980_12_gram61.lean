module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box12.Bounds

/-! # Gram checks for row 6980 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box6980_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram23_right.bind (run row6980Orientation.signs 5 0x54866481843140316430))).map Grid.toRows)
private def box6980_12_gram61_run0 : Option (Grid 12) := box6980_12_gram61_run0Rows.map Grid.ofRows
private theorem box6980_12_gram61_run0_eq : (box6980_12_gram23_right.bind (run row6980Orientation.signs 5 0x54866481843140316430)) = box6980_12_gram61_run0 := by decide +kernel

private theorem box6980_12_gram61_run : box6980_12_gram23_right.bind (run row6980Orientation.signs 5 0x54866481843140316430) = box6980_12_gram61_run0 :=
  box6980_12_gram61_run0_eq

private def box6980_12_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram61_run0 0 0 3 5 (-102555490211516) false).map Grid.toRows)
private def box6980_12_gram61_left : Option (Grid 12) := box6980_12_gram61_leftRows.map Grid.ofRows
private theorem box6980_12_gram61_left_eq : splitChild? row6980Orientation.signs box6980_12_gram61_run0 0 0 3 5 (-102555490211516) false = box6980_12_gram61_left := by decide +kernel

private def box6980_12_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram61_run0 0 0 3 5 (-102555490211516) true).map Grid.toRows)
private def box6980_12_gram61_right : Option (Grid 12) := box6980_12_gram61_rightRows.map Grid.ofRows
private theorem box6980_12_gram61_right_eq : splitChild? row6980Orientation.signs box6980_12_gram61_run0 0 0 3 5 (-102555490211516) true = box6980_12_gram61_right := by decide +kernel

private def box6980_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram61_left.bind (run row6980Orientation.signs 8 0x618581656583867387536153536176516531718351638753))).map Grid.toRows)
private def box6980_12_gram62_run0 : Option (Grid 12) := box6980_12_gram62_run0Rows.map Grid.ofRows
private theorem box6980_12_gram62_run0_eq : (box6980_12_gram61_left.bind (run row6980Orientation.signs 8 0x618581656583867387536153536176516531718351638753)) = box6980_12_gram62_run0 := by decide +kernel

private def box6980_12_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram62_run0.bind (run row6980Orientation.signs 4 0x6185816565838673))).map Grid.toRows)
private def box6980_12_gram62_run8 : Option (Grid 12) := box6980_12_gram62_run8Rows.map Grid.ofRows
private theorem box6980_12_gram62_run8_eq : (box6980_12_gram62_run0.bind (run row6980Orientation.signs 4 0x6185816565838673)) = box6980_12_gram62_run8 := by decide +kernel

private theorem box6980_12_gram62_run : box6980_12_gram61_left.bind (run row6980Orientation.signs 12 0x618581656583867387536153536176516531718351638753) = box6980_12_gram62_run8 :=
  run_from_eq row6980Orientation.signs 8 4 0x618581656583867387536153536176516531718351638753 box6980_12_gram62_run0_eq (box6980_12_gram62_run8_eq)

def box6980_12_gram62 : Tree 12 := .close 12 0x618581656583867387536153536176516531718351638753
private theorem box6980_12_gram62_checked : box6980_12_gram62.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram61_left = true :=
  Tree.checkToFrom_close_eq box6980_12_gram62_run (by decide +kernel)

private def box6980_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram61_right.bind (run row6980Orientation.signs 8 0x915495835483918351839543814393418490917290727251927021709740978593859543907290529271725121709785938595439143904391729071725190319785938595439143217054989385928595439385954372519384843174305473706387537653815354315031))).map Grid.toRows)
private def box6980_12_gram63_run0 : Option (Grid 12) := box6980_12_gram63_run0Rows.map Grid.ofRows
private theorem box6980_12_gram63_run0_eq : (box6980_12_gram61_right.bind (run row6980Orientation.signs 8 0x915495835483918351839543814393418490917290727251927021709740978593859543907290529271725121709785938595439143904391729071725190319785938595439143217054989385928595439385954372519384843174305473706387537653815354315031)) = box6980_12_gram63_run0 := by decide +kernel

private def box6980_12_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram63_run0.bind (run row6980Orientation.signs 8 0x9154958354839183518395438143934184909172907272519270217097409785938595439072905292717251217097859385954391439043917290717251903197859385954391432170549893859285954393859543725193848431))).map Grid.toRows)
private def box6980_12_gram63_run8 : Option (Grid 12) := box6980_12_gram63_run8Rows.map Grid.ofRows
private theorem box6980_12_gram63_run8_eq : (box6980_12_gram63_run0.bind (run row6980Orientation.signs 8 0x9154958354839183518395438143934184909172907272519270217097409785938595439072905292717251217097859385954391439043917290717251903197859385954391432170549893859285954393859543725193848431)) = box6980_12_gram63_run8 := by decide +kernel

private def box6980_12_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram63_run8.bind (run row6980Orientation.signs 8 0x91549583548391835183954381439341849091729072725192702170974097859385954390729052927172512170978593859543914390439172907172519031978593859543914321705498))).map Grid.toRows)
private def box6980_12_gram63_run16 : Option (Grid 12) := box6980_12_gram63_run16Rows.map Grid.ofRows
private theorem box6980_12_gram63_run16_eq : (box6980_12_gram63_run8.bind (run row6980Orientation.signs 8 0x91549583548391835183954381439341849091729072725192702170974097859385954390729052927172512170978593859543914390439172907172519031978593859543914321705498)) = box6980_12_gram63_run16 := by decide +kernel

private def box6980_12_gram63_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram63_run16.bind (run row6980Orientation.signs 8 0x915495835483918351839543814393418490917290727251927021709740978593859543907290529271725121709785938595439143904391729071))).map Grid.toRows)
private def box6980_12_gram63_run24 : Option (Grid 12) := box6980_12_gram63_run24Rows.map Grid.ofRows
private theorem box6980_12_gram63_run24_eq : (box6980_12_gram63_run16.bind (run row6980Orientation.signs 8 0x915495835483918351839543814393418490917290727251927021709740978593859543907290529271725121709785938595439143904391729071)) = box6980_12_gram63_run24 := by decide +kernel

private def box6980_12_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram63_run24.bind (run row6980Orientation.signs 8 0x9154958354839183518395438143934184909172907272519270217097409785938595439072905292717251))).map Grid.toRows)
private def box6980_12_gram63_run32 : Option (Grid 12) := box6980_12_gram63_run32Rows.map Grid.ofRows
private theorem box6980_12_gram63_run32_eq : (box6980_12_gram63_run24.bind (run row6980Orientation.signs 8 0x9154958354839183518395438143934184909172907272519270217097409785938595439072905292717251)) = box6980_12_gram63_run32 := by decide +kernel

private def box6980_12_gram63_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram63_run32.bind (run row6980Orientation.signs 8 0x91549583548391835183954381439341849091729072725192702170))).map Grid.toRows)
private def box6980_12_gram63_run40 : Option (Grid 12) := box6980_12_gram63_run40Rows.map Grid.ofRows
private theorem box6980_12_gram63_run40_eq : (box6980_12_gram63_run32.bind (run row6980Orientation.signs 8 0x91549583548391835183954381439341849091729072725192702170)) = box6980_12_gram63_run40 := by decide +kernel

private def box6980_12_gram63_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram63_run40.bind (run row6980Orientation.signs 6 0x915495835483918351839543))).map Grid.toRows)
private def box6980_12_gram63_run48 : Option (Grid 12) := box6980_12_gram63_run48Rows.map Grid.ofRows
private theorem box6980_12_gram63_run48_eq : (box6980_12_gram63_run40.bind (run row6980Orientation.signs 6 0x915495835483918351839543)) = box6980_12_gram63_run48 := by decide +kernel

private theorem box6980_12_gram63_run : box6980_12_gram61_right.bind (run row6980Orientation.signs 54 0x915495835483918351839543814393418490917290727251927021709740978593859543907290529271725121709785938595439143904391729071725190319785938595439143217054989385928595439385954372519384843174305473706387537653815354315031) = box6980_12_gram63_run48 :=
  run_from_eq row6980Orientation.signs 8 46 0x915495835483918351839543814393418490917290727251927021709740978593859543907290529271725121709785938595439143904391729071725190319785938595439143217054989385928595439385954372519384843174305473706387537653815354315031 box6980_12_gram63_run0_eq (run_from_eq row6980Orientation.signs 8 38 0x9154958354839183518395438143934184909172907272519270217097409785938595439072905292717251217097859385954391439043917290717251903197859385954391432170549893859285954393859543725193848431 box6980_12_gram63_run8_eq (run_from_eq row6980Orientation.signs 8 30 0x91549583548391835183954381439341849091729072725192702170974097859385954390729052927172512170978593859543914390439172907172519031978593859543914321705498 box6980_12_gram63_run16_eq (run_from_eq row6980Orientation.signs 8 22 0x915495835483918351839543814393418490917290727251927021709740978593859543907290529271725121709785938595439143904391729071 box6980_12_gram63_run24_eq (run_from_eq row6980Orientation.signs 8 14 0x9154958354839183518395438143934184909172907272519270217097409785938595439072905292717251 box6980_12_gram63_run32_eq (run_from_eq row6980Orientation.signs 8 6 0x91549583548391835183954381439341849091729072725192702170 box6980_12_gram63_run40_eq (box6980_12_gram63_run48_eq))))))

def box6980_12_gram63 : Tree 12 := .close 54 0x915495835483918351839543814393418490917290727251927021709740978593859543907290529271725121709785938595439143904391729071725190319785938595439143217054989385928595439385954372519384843174305473706387537653815354315031
private theorem box6980_12_gram63_checked : box6980_12_gram63.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram61_right = true :=
  Tree.checkToFrom_close_eq box6980_12_gram63_run (by decide +kernel)

def box6980_12_gram61 : Tree 12 := .split 5 0x54866481843140316430 3 5 (-102555490211516) box6980_12_gram62 box6980_12_gram63
theorem box6980_12_gram61_checked : box6980_12_gram61.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram23_right = true :=
  Tree.checkToFrom_split_eq box6980_12_gram61_run box6980_12_gram61_left_eq box6980_12_gram61_right_eq box6980_12_gram62_checked box6980_12_gram63_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
