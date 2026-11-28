module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box11.Bounds

/-! # Gram checks for row 27658 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram40_left.bind (run row27658Orientation.signs 10 0x7320321021303210213032102130321021303270))).map Grid.toRows)
private def box27658_11_gram41_run0 : Option (Grid 12) := box27658_11_gram41_run0Rows.map Grid.ofRows
private theorem box27658_11_gram41_run0_eq : (box27658_11_gram40_left.bind (run row27658Orientation.signs 10 0x7320321021303210213032102130321021303270)) = box27658_11_gram41_run0 := by decide +kernel

private theorem box27658_11_gram41_run : box27658_11_gram40_left.bind (run row27658Orientation.signs 10 0x7320321021303210213032102130321021303270) = box27658_11_gram41_run0 :=
  box27658_11_gram41_run0_eq

private def box27658_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram41_run0 0 0 1 7 (-92663385251509) false).map Grid.toRows)
private def box27658_11_gram41_left : Option (Grid 12) := box27658_11_gram41_leftRows.map Grid.ofRows
private theorem box27658_11_gram41_left_eq : splitChild? row27658Orientation.signs box27658_11_gram41_run0 0 0 1 7 (-92663385251509) false = box27658_11_gram41_left := by decide +kernel

private def box27658_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram41_run0 0 0 1 7 (-92663385251509) true).map Grid.toRows)
private def box27658_11_gram41_right : Option (Grid 12) := box27658_11_gram41_rightRows.map Grid.ofRows
private theorem box27658_11_gram41_right_eq : splitChild? row27658Orientation.signs box27658_11_gram41_run0 0 0 1 7 (-92663385251509) true = box27658_11_gram41_right := by decide +kernel

private theorem box27658_11_gram42_run : box27658_11_gram41_left.bind (run row27658Orientation.signs 0 0x0) = box27658_11_gram41_left :=
  run_from_zero row27658Orientation.signs 0 box27658_11_gram41_left

private def box27658_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram41_left 0 0 0 7 (47528003576964) false).map Grid.toRows)
private def box27658_11_gram42_left : Option (Grid 12) := box27658_11_gram42_leftRows.map Grid.ofRows
private theorem box27658_11_gram42_left_eq : splitChild? row27658Orientation.signs box27658_11_gram41_left 0 0 0 7 (47528003576964) false = box27658_11_gram42_left := by decide +kernel

private def box27658_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram41_left 0 0 0 7 (47528003576964) true).map Grid.toRows)
private def box27658_11_gram42_right : Option (Grid 12) := box27658_11_gram42_rightRows.map Grid.ofRows
private theorem box27658_11_gram42_right_eq : splitChild? row27658Orientation.signs box27658_11_gram41_left 0 0 0 7 (47528003576964) true = box27658_11_gram42_right := by decide +kernel

private def box27658_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram42_left.bind (run row27658Orientation.signs 2 0x73207310))).map Grid.toRows)
private def box27658_11_gram43_run0 : Option (Grid 12) := box27658_11_gram43_run0Rows.map Grid.ofRows
private theorem box27658_11_gram43_run0_eq : (box27658_11_gram42_left.bind (run row27658Orientation.signs 2 0x73207310)) = box27658_11_gram43_run0 := by decide +kernel

private theorem box27658_11_gram43_run : box27658_11_gram42_left.bind (run row27658Orientation.signs 2 0x73207310) = box27658_11_gram43_run0 :=
  box27658_11_gram43_run0_eq

def box27658_11_gram43 : Tree 12 := .close 2 0x73207310
private theorem box27658_11_gram43_checked : box27658_11_gram43.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram42_left = true :=
  Tree.checkToFrom_close_eq box27658_11_gram43_run (by decide +kernel)

private def box27658_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram42_right.bind (run row27658Orientation.signs 8 0x50735321502173203210213032707310))).map Grid.toRows)
private def box27658_11_gram44_run0 : Option (Grid 12) := box27658_11_gram44_run0Rows.map Grid.ofRows
private theorem box27658_11_gram44_run0_eq : (box27658_11_gram42_right.bind (run row27658Orientation.signs 8 0x50735321502173203210213032707310)) = box27658_11_gram44_run0 := by decide +kernel

private theorem box27658_11_gram44_run : box27658_11_gram42_right.bind (run row27658Orientation.signs 8 0x50735321502173203210213032707310) = box27658_11_gram44_run0 :=
  box27658_11_gram44_run0_eq

private def box27658_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram44_run0 0 0 1 7 (-103857954392577) false).map Grid.toRows)
private def box27658_11_gram44_left : Option (Grid 12) := box27658_11_gram44_leftRows.map Grid.ofRows
private theorem box27658_11_gram44_left_eq : splitChild? row27658Orientation.signs box27658_11_gram44_run0 0 0 1 7 (-103857954392577) false = box27658_11_gram44_left := by decide +kernel

private def box27658_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram44_run0 0 0 1 7 (-103857954392577) true).map Grid.toRows)
private def box27658_11_gram44_right : Option (Grid 12) := box27658_11_gram44_rightRows.map Grid.ofRows
private theorem box27658_11_gram44_right_eq : splitChild? row27658Orientation.signs box27658_11_gram44_run0 0 0 1 7 (-103857954392577) true = box27658_11_gram44_right := by decide +kernel

private def box27658_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram44_left.bind (run row27658Orientation.signs 3 0x405154715071))).map Grid.toRows)
private def box27658_11_gram45_run0 : Option (Grid 12) := box27658_11_gram45_run0Rows.map Grid.ofRows
private theorem box27658_11_gram45_run0_eq : (box27658_11_gram44_left.bind (run row27658Orientation.signs 3 0x405154715071)) = box27658_11_gram45_run0 := by decide +kernel

private theorem box27658_11_gram45_run : box27658_11_gram44_left.bind (run row27658Orientation.signs 3 0x405154715071) = box27658_11_gram45_run0 :=
  box27658_11_gram45_run0_eq

private def box27658_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram45_run0 0 0 0 7 (58544020162897) false).map Grid.toRows)
private def box27658_11_gram45_left : Option (Grid 12) := box27658_11_gram45_leftRows.map Grid.ofRows
private theorem box27658_11_gram45_left_eq : splitChild? row27658Orientation.signs box27658_11_gram45_run0 0 0 0 7 (58544020162897) false = box27658_11_gram45_left := by decide +kernel

private def box27658_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram45_run0 0 0 0 7 (58544020162897) true).map Grid.toRows)
private def box27658_11_gram45_right : Option (Grid 12) := box27658_11_gram45_rightRows.map Grid.ofRows
private theorem box27658_11_gram45_right_eq : splitChild? row27658Orientation.signs box27658_11_gram45_run0 0 0 0 7 (58544020162897) true = box27658_11_gram45_right := by decide +kernel

private def box27658_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram45_left.bind (run row27658Orientation.signs 1 0x5170))).map Grid.toRows)
private def box27658_11_gram46_run0 : Option (Grid 12) := box27658_11_gram46_run0Rows.map Grid.ofRows
private theorem box27658_11_gram46_run0_eq : (box27658_11_gram45_left.bind (run row27658Orientation.signs 1 0x5170)) = box27658_11_gram46_run0 := by decide +kernel

private theorem box27658_11_gram46_run : box27658_11_gram45_left.bind (run row27658Orientation.signs 1 0x5170) = box27658_11_gram46_run0 :=
  box27658_11_gram46_run0_eq

def box27658_11_gram46 : Tree 12 := .close 1 0x5170
private theorem box27658_11_gram46_checked : box27658_11_gram46.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram45_left = true :=
  Tree.checkToFrom_close_eq box27658_11_gram46_run (by decide +kernel)

private def box27658_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram45_right.bind (run row27658Orientation.signs 13 0xb384b290847043505310b084b083807380713270974095407310))).map Grid.toRows)
private def box27658_11_gram47_run0 : Option (Grid 12) := box27658_11_gram47_run0Rows.map Grid.ofRows
private theorem box27658_11_gram47_run0_eq : (box27658_11_gram45_right.bind (run row27658Orientation.signs 13 0xb384b290847043505310b084b083807380713270974095407310)) = box27658_11_gram47_run0 := by decide +kernel

private theorem box27658_11_gram47_run : box27658_11_gram45_right.bind (run row27658Orientation.signs 13 0xb384b290847043505310b084b083807380713270974095407310) = box27658_11_gram47_run0 :=
  box27658_11_gram47_run0_eq

private def box27658_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram47_run0 0 0 1 7 (-109455238963111) false).map Grid.toRows)
private def box27658_11_gram47_left : Option (Grid 12) := box27658_11_gram47_leftRows.map Grid.ofRows
private theorem box27658_11_gram47_left_eq : splitChild? row27658Orientation.signs box27658_11_gram47_run0 0 0 1 7 (-109455238963111) false = box27658_11_gram47_left := by decide +kernel

private def box27658_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram47_run0 0 0 1 7 (-109455238963111) true).map Grid.toRows)
private def box27658_11_gram47_right : Option (Grid 12) := box27658_11_gram47_rightRows.map Grid.ofRows
private theorem box27658_11_gram47_right_eq : splitChild? row27658Orientation.signs box27658_11_gram47_run0 0 0 1 7 (-109455238963111) true = box27658_11_gram47_right := by decide +kernel

private def box27658_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram47_left.bind (run row27658Orientation.signs 32 0x956295325271213065bab5a6b6a532959265b59392539562b3526532b621954065bab2966395926592539053615265326132b2818271b621954065bab29663959265b18481936152b2818271b621987065bab296b1849174b593819392539053b281b6219870927097409540b296b284b1849174819392539053b281b6219870847092704270917097409540b384b184b193819390536132b281425140515341987084708270917043509740954032109174b193907380735471437182715271807150715021917021707310))).map Grid.toRows)
private def box27658_11_gram48_run0 : Option (Grid 12) := box27658_11_gram48_run0Rows.map Grid.ofRows
private theorem box27658_11_gram48_run0_eq : (box27658_11_gram47_left.bind (run row27658Orientation.signs 32 0x956295325271213065bab5a6b6a532959265b59392539562b3526532b621954065bab2966395926592539053615265326132b2818271b621954065bab29663959265b18481936152b2818271b621987065bab296b1849174b593819392539053b281b6219870927097409540b296b284b1849174819392539053b281b6219870847092704270917097409540b384b184b193819390536132b281425140515341987084708270917043509740954032109174b193907380735471437182715271807150715021917021707310)) = box27658_11_gram48_run0 := by decide +kernel

private def box27658_11_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram48_run0.bind (run row27658Orientation.signs 32 0x956295325271213065bab5a6b6a532959265b59392539562b3526532b621954065bab2966395926592539053615265326132b2818271b621954065bab29663959265b18481936152b2818271b621987065bab296b1849174b593819392539053b281b6219870927097409540b296b284b1849174819392539053b281b6219870847092704270917097409540))).map Grid.toRows)
private def box27658_11_gram48_run32 : Option (Grid 12) := box27658_11_gram48_run32Rows.map Grid.ofRows
private theorem box27658_11_gram48_run32_eq : (box27658_11_gram48_run0.bind (run row27658Orientation.signs 32 0x956295325271213065bab5a6b6a532959265b59392539562b3526532b621954065bab2966395926592539053615265326132b2818271b621954065bab29663959265b18481936152b2818271b621987065bab296b1849174b593819392539053b281b6219870927097409540b296b284b1849174819392539053b281b6219870847092704270917097409540)) = box27658_11_gram48_run32 := by decide +kernel

private def box27658_11_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram48_run32.bind (run row27658Orientation.signs 32 0x956295325271213065bab5a6b6a532959265b59392539562b3526532b621954065bab2966395926592539053615265326132b2818271b621954065bab29663959265b18481936152b2818271))).map Grid.toRows)
private def box27658_11_gram48_run64 : Option (Grid 12) := box27658_11_gram48_run64Rows.map Grid.ofRows
private theorem box27658_11_gram48_run64_eq : (box27658_11_gram48_run32.bind (run row27658Orientation.signs 32 0x956295325271213065bab5a6b6a532959265b59392539562b3526532b621954065bab2966395926592539053615265326132b2818271b621954065bab29663959265b18481936152b2818271)) = box27658_11_gram48_run64 := by decide +kernel

private def box27658_11_gram48_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram48_run64.bind (run row27658Orientation.signs 6 0x956295325271213065bab5a6))).map Grid.toRows)
private def box27658_11_gram48_run96 : Option (Grid 12) := box27658_11_gram48_run96Rows.map Grid.ofRows
private theorem box27658_11_gram48_run96_eq : (box27658_11_gram48_run64.bind (run row27658Orientation.signs 6 0x956295325271213065bab5a6)) = box27658_11_gram48_run96 := by decide +kernel

private theorem box27658_11_gram48_run : box27658_11_gram47_left.bind (run row27658Orientation.signs 102 0x956295325271213065bab5a6b6a532959265b59392539562b3526532b621954065bab2966395926592539053615265326132b2818271b621954065bab29663959265b18481936152b2818271b621987065bab296b1849174b593819392539053b281b6219870927097409540b296b284b1849174819392539053b281b6219870847092704270917097409540b384b184b193819390536132b281425140515341987084708270917043509740954032109174b193907380735471437182715271807150715021917021707310) = box27658_11_gram48_run96 :=
  run_from_eq row27658Orientation.signs 32 70 0x956295325271213065bab5a6b6a532959265b59392539562b3526532b621954065bab2966395926592539053615265326132b2818271b621954065bab29663959265b18481936152b2818271b621987065bab296b1849174b593819392539053b281b6219870927097409540b296b284b1849174819392539053b281b6219870847092704270917097409540b384b184b193819390536132b281425140515341987084708270917043509740954032109174b193907380735471437182715271807150715021917021707310 box27658_11_gram48_run0_eq (run_from_eq row27658Orientation.signs 32 38 0x956295325271213065bab5a6b6a532959265b59392539562b3526532b621954065bab2966395926592539053615265326132b2818271b621954065bab29663959265b18481936152b2818271b621987065bab296b1849174b593819392539053b281b6219870927097409540b296b284b1849174819392539053b281b6219870847092704270917097409540 box27658_11_gram48_run32_eq (run_from_eq row27658Orientation.signs 32 6 0x956295325271213065bab5a6b6a532959265b59392539562b3526532b621954065bab2966395926592539053615265326132b2818271b621954065bab29663959265b18481936152b2818271 box27658_11_gram48_run64_eq (box27658_11_gram48_run96_eq)))

def box27658_11_gram48 : Tree 12 := .close 102 0x956295325271213065bab5a6b6a532959265b59392539562b3526532b621954065bab2966395926592539053615265326132b2818271b621954065bab29663959265b18481936152b2818271b621987065bab296b1849174b593819392539053b281b6219870927097409540b296b284b1849174819392539053b281b6219870847092704270917097409540b384b184b193819390536132b281425140515341987084708270917043509740954032109174b193907380735471437182715271807150715021917021707310
private theorem box27658_11_gram48_checked : box27658_11_gram48.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram47_left = true :=
  Tree.checkToFrom_close_eq box27658_11_gram48_run (by decide +kernel)

private def box27658_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram47_right.bind (run row27658Orientation.signs 32 0x65939563956263529540321065bab5934051b621b384b284b1848193987382739253905391526132b281847043509840954021307320531052103210b19380739253905354718271527142715071425150213270917021707310))).map Grid.toRows)
private def box27658_11_gram49_run0 : Option (Grid 12) := box27658_11_gram49_run0Rows.map Grid.ofRows
private theorem box27658_11_gram49_run0_eq : (box27658_11_gram47_right.bind (run row27658Orientation.signs 32 0x65939563956263529540321065bab5934051b621b384b284b1848193987382739253905391526132b281847043509840954021307320531052103210b19380739253905354718271527142715071425150213270917021707310)) = box27658_11_gram49_run0 := by decide +kernel

private def box27658_11_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram49_run0.bind (run row27658Orientation.signs 13 0x65939563956263529540321065bab5934051b621b384b284b184))).map Grid.toRows)
private def box27658_11_gram49_run32 : Option (Grid 12) := box27658_11_gram49_run32Rows.map Grid.ofRows
private theorem box27658_11_gram49_run32_eq : (box27658_11_gram49_run0.bind (run row27658Orientation.signs 13 0x65939563956263529540321065bab5934051b621b384b284b184)) = box27658_11_gram49_run32 := by decide +kernel

private theorem box27658_11_gram49_run : box27658_11_gram47_right.bind (run row27658Orientation.signs 45 0x65939563956263529540321065bab5934051b621b384b284b1848193987382739253905391526132b281847043509840954021307320531052103210b19380739253905354718271527142715071425150213270917021707310) = box27658_11_gram49_run32 :=
  run_from_eq row27658Orientation.signs 32 13 0x65939563956263529540321065bab5934051b621b384b284b1848193987382739253905391526132b281847043509840954021307320531052103210b19380739253905354718271527142715071425150213270917021707310 box27658_11_gram49_run0_eq (box27658_11_gram49_run32_eq)

def box27658_11_gram49 : Tree 12 := .close 45 0x65939563956263529540321065bab5934051b621b384b284b1848193987382739253905391526132b281847043509840954021307320531052103210b19380739253905354718271527142715071425150213270917021707310
private theorem box27658_11_gram49_checked : box27658_11_gram49.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram47_right = true :=
  Tree.checkToFrom_close_eq box27658_11_gram49_run (by decide +kernel)

def box27658_11_gram47 : Tree 12 := .split 13 0xb384b290847043505310b084b083807380713270974095407310 1 7 (-109455238963111) box27658_11_gram48 box27658_11_gram49
private theorem box27658_11_gram47_checked : box27658_11_gram47.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram45_right = true :=
  Tree.checkToFrom_split_eq box27658_11_gram47_run box27658_11_gram47_left_eq box27658_11_gram47_right_eq box27658_11_gram48_checked box27658_11_gram49_checked

def box27658_11_gram45 : Tree 12 := .split 3 0x405154715071 0 7 (58544020162897) box27658_11_gram46 box27658_11_gram47
private theorem box27658_11_gram45_checked : box27658_11_gram45.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram44_left = true :=
  Tree.checkToFrom_split_eq box27658_11_gram45_run box27658_11_gram45_left_eq box27658_11_gram45_right_eq box27658_11_gram46_checked box27658_11_gram47_checked

private def box27658_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram44_right.bind (run row27658Orientation.signs 32 0xa1656593619395739563a1b291b2b18263526152b2818271213073205310321065bab296a296b1848193b6218470a95098409740b54095402130b284b184b08481939873827391739073807392536132b2814251705150219870847054703270917097409540b14021307320731053103210705140515021b29021305210b084b08382738073a05254715071407132707310))).map Grid.toRows)
private def box27658_11_gram50_run0 : Option (Grid 12) := box27658_11_gram50_run0Rows.map Grid.ofRows
private theorem box27658_11_gram50_run0_eq : (box27658_11_gram44_right.bind (run row27658Orientation.signs 32 0xa1656593619395739563a1b291b2b18263526152b2818271213073205310321065bab296a296b1848193b6218470a95098409740b54095402130b284b184b08481939873827391739073807392536132b2814251705150219870847054703270917097409540b14021307320731053103210705140515021b29021305210b084b08382738073a05254715071407132707310)) = box27658_11_gram50_run0 := by decide +kernel

private def box27658_11_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram50_run0.bind (run row27658Orientation.signs 32 0xa1656593619395739563a1b291b2b18263526152b2818271213073205310321065bab296a296b1848193b6218470a95098409740b54095402130b284b184b08481939873827391739073807392536132b281))).map Grid.toRows)
private def box27658_11_gram50_run32 : Option (Grid 12) := box27658_11_gram50_run32Rows.map Grid.ofRows
private theorem box27658_11_gram50_run32_eq : (box27658_11_gram50_run0.bind (run row27658Orientation.signs 32 0xa1656593619395739563a1b291b2b18263526152b2818271213073205310321065bab296a296b1848193b6218470a95098409740b54095402130b284b184b08481939873827391739073807392536132b281)) = box27658_11_gram50_run32 := by decide +kernel

private def box27658_11_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram50_run32.bind (run row27658Orientation.signs 9 0xa1656593619395739563a1b291b2b1826352))).map Grid.toRows)
private def box27658_11_gram50_run64 : Option (Grid 12) := box27658_11_gram50_run64Rows.map Grid.ofRows
private theorem box27658_11_gram50_run64_eq : (box27658_11_gram50_run32.bind (run row27658Orientation.signs 9 0xa1656593619395739563a1b291b2b1826352)) = box27658_11_gram50_run64 := by decide +kernel

private theorem box27658_11_gram50_run : box27658_11_gram44_right.bind (run row27658Orientation.signs 73 0xa1656593619395739563a1b291b2b18263526152b2818271213073205310321065bab296a296b1848193b6218470a95098409740b54095402130b284b184b08481939873827391739073807392536132b2814251705150219870847054703270917097409540b14021307320731053103210705140515021b29021305210b084b08382738073a05254715071407132707310) = box27658_11_gram50_run64 :=
  run_from_eq row27658Orientation.signs 32 41 0xa1656593619395739563a1b291b2b18263526152b2818271213073205310321065bab296a296b1848193b6218470a95098409740b54095402130b284b184b08481939873827391739073807392536132b2814251705150219870847054703270917097409540b14021307320731053103210705140515021b29021305210b084b08382738073a05254715071407132707310 box27658_11_gram50_run0_eq (run_from_eq row27658Orientation.signs 32 9 0xa1656593619395739563a1b291b2b18263526152b2818271213073205310321065bab296a296b1848193b6218470a95098409740b54095402130b284b184b08481939873827391739073807392536132b281 box27658_11_gram50_run32_eq (box27658_11_gram50_run64_eq))

def box27658_11_gram50 : Tree 12 := .close 73 0xa1656593619395739563a1b291b2b18263526152b2818271213073205310321065bab296a296b1848193b6218470a95098409740b54095402130b284b184b08481939873827391739073807392536132b2814251705150219870847054703270917097409540b14021307320731053103210705140515021b29021305210b084b08382738073a05254715071407132707310
private theorem box27658_11_gram50_checked : box27658_11_gram50.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram44_right = true :=
  Tree.checkToFrom_close_eq box27658_11_gram50_run (by decide +kernel)

def box27658_11_gram44 : Tree 12 := .split 8 0x50735321502173203210213032707310 1 7 (-103857954392577) box27658_11_gram45 box27658_11_gram50
private theorem box27658_11_gram44_checked : box27658_11_gram44.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram42_right = true :=
  Tree.checkToFrom_split_eq box27658_11_gram44_run box27658_11_gram44_left_eq box27658_11_gram44_right_eq box27658_11_gram45_checked box27658_11_gram50_checked

def box27658_11_gram42 : Tree 12 := .split 0 0x0 0 7 (47528003576964) box27658_11_gram43 box27658_11_gram44
private theorem box27658_11_gram42_checked : box27658_11_gram42.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram41_left = true :=
  Tree.checkToFrom_split_eq box27658_11_gram42_run box27658_11_gram42_left_eq box27658_11_gram42_right_eq box27658_11_gram43_checked box27658_11_gram44_checked

private def box27658_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram41_right.bind (run row27658Orientation.signs 12 0x703171307320731032107031713021307310703132707310))).map Grid.toRows)
private def box27658_11_gram51_run0 : Option (Grid 12) := box27658_11_gram51_run0Rows.map Grid.ofRows
private theorem box27658_11_gram51_run0_eq : (box27658_11_gram41_right.bind (run row27658Orientation.signs 12 0x703171307320731032107031713021307310703132707310)) = box27658_11_gram51_run0 := by decide +kernel

private theorem box27658_11_gram51_run : box27658_11_gram41_right.bind (run row27658Orientation.signs 12 0x703171307320731032107031713021307310703132707310) = box27658_11_gram51_run0 :=
  box27658_11_gram51_run0_eq

def box27658_11_gram51 : Tree 12 := .close 12 0x703171307320731032107031713021307310703132707310
private theorem box27658_11_gram51_checked : box27658_11_gram51.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram41_right = true :=
  Tree.checkToFrom_close_eq box27658_11_gram51_run (by decide +kernel)

def box27658_11_gram41 : Tree 12 := .split 10 0x7320321021303210213032102130321021303270 1 7 (-92663385251509) box27658_11_gram42 box27658_11_gram51
theorem box27658_11_gram41_checked : box27658_11_gram41.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram40_left = true :=
  Tree.checkToFrom_split_eq box27658_11_gram41_run box27658_11_gram41_left_eq box27658_11_gram41_right_eq box27658_11_gram42_checked box27658_11_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
