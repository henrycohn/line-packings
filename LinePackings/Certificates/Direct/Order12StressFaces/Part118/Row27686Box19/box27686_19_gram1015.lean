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
private def box27686_19_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1011_right.bind (run row27686Orientation.signs 4 0x9143437176517031))).map Grid.toRows)
private def box27686_19_gram1015_run0 : Option (Grid 12) := box27686_19_gram1015_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1015_run0_eq : (box27686_19_gram1011_right.bind (run row27686Orientation.signs 4 0x9143437176517031)) = box27686_19_gram1015_run0 := by decide +kernel

private theorem box27686_19_gram1015_run : box27686_19_gram1011_right.bind (run row27686Orientation.signs 4 0x9143437176517031) = box27686_19_gram1015_run0 :=
  box27686_19_gram1015_run0_eq

private def box27686_19_gram1015_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1015_run0 0 0 1 10 (81242858479228) false).map Grid.toRows)
private def box27686_19_gram1015_left : Option (Grid 12) := box27686_19_gram1015_leftRows.map Grid.ofRows
private theorem box27686_19_gram1015_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1015_run0 0 0 1 10 (81242858479228) false = box27686_19_gram1015_left := by decide +kernel

private def box27686_19_gram1015_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1015_run0 0 0 1 10 (81242858479228) true).map Grid.toRows)
private def box27686_19_gram1015_right : Option (Grid 12) := box27686_19_gram1015_rightRows.map Grid.ofRows
private theorem box27686_19_gram1015_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1015_run0 0 0 1 10 (81242858479228) true = box27686_19_gram1015_right := by decide +kernel

private def box27686_19_gram1016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1015_left.bind (run row27686Orientation.signs 6 0x54719830807387a175a1a471))).map Grid.toRows)
private def box27686_19_gram1016_run0 : Option (Grid 12) := box27686_19_gram1016_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1016_run0_eq : (box27686_19_gram1015_left.bind (run row27686Orientation.signs 6 0x54719830807387a175a1a471)) = box27686_19_gram1016_run0 := by decide +kernel

private theorem box27686_19_gram1016_run : box27686_19_gram1015_left.bind (run row27686Orientation.signs 6 0x54719830807387a175a1a471) = box27686_19_gram1016_run0 :=
  box27686_19_gram1016_run0_eq

private def box27686_19_gram1016_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1016_run0 0 0 3 7 (106379365111458) false).map Grid.toRows)
private def box27686_19_gram1016_left : Option (Grid 12) := box27686_19_gram1016_leftRows.map Grid.ofRows
private theorem box27686_19_gram1016_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1016_run0 0 0 3 7 (106379365111458) false = box27686_19_gram1016_left := by decide +kernel

private def box27686_19_gram1016_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1016_run0 0 0 3 7 (106379365111458) true).map Grid.toRows)
private def box27686_19_gram1016_right : Option (Grid 12) := box27686_19_gram1016_rightRows.map Grid.ofRows
private theorem box27686_19_gram1016_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1016_run0 0 0 3 7 (106379365111458) true = box27686_19_gram1016_right := by decide +kernel

private def box27686_19_gram1017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1016_left.bind (run row27686Orientation.signs 22 0x84909830217380737653637287a14051503184a0849032708173a0735073765363726072a371537170313270))).map Grid.toRows)
private def box27686_19_gram1017_run0 : Option (Grid 12) := box27686_19_gram1017_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1017_run0_eq : (box27686_19_gram1016_left.bind (run row27686Orientation.signs 22 0x84909830217380737653637287a14051503184a0849032708173a0735073765363726072a371537170313270)) = box27686_19_gram1017_run0 := by decide +kernel

private theorem box27686_19_gram1017_run : box27686_19_gram1016_left.bind (run row27686Orientation.signs 22 0x84909830217380737653637287a14051503184a0849032708173a0735073765363726072a371537170313270) = box27686_19_gram1017_run0 :=
  box27686_19_gram1017_run0_eq

private def box27686_19_gram1017_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1017_run0 0 0 1 7 (-29599474226615) false).map Grid.toRows)
private def box27686_19_gram1017_left : Option (Grid 12) := box27686_19_gram1017_leftRows.map Grid.ofRows
private theorem box27686_19_gram1017_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1017_run0 0 0 1 7 (-29599474226615) false = box27686_19_gram1017_left := by decide +kernel

private def box27686_19_gram1017_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1017_run0 0 0 1 7 (-29599474226615) true).map Grid.toRows)
private def box27686_19_gram1017_right : Option (Grid 12) := box27686_19_gram1017_rightRows.map Grid.ofRows
private theorem box27686_19_gram1017_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1017_run0 0 0 1 7 (-29599474226615) true = box27686_19_gram1017_right := by decide +kernel

private def box27686_19_gram1018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1017_left.bind (run row27686Orientation.signs 32 0x618086b996b8967561756084849381939783867361738073975364539843763287a184a15471637153714371405195416370327043a76175608491749783918381738073765364536472607287a175a184a142a1a4715471637153714371a27170316370))).map Grid.toRows)
private def box27686_19_gram1018_run0 : Option (Grid 12) := box27686_19_gram1018_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1018_run0_eq : (box27686_19_gram1017_left.bind (run row27686Orientation.signs 32 0x618086b996b8967561756084849381939783867361738073975364539843763287a184a15471637153714371405195416370327043a76175608491749783918381738073765364536472607287a175a184a142a1a4715471637153714371a27170316370)) = box27686_19_gram1018_run0 := by decide +kernel

private def box27686_19_gram1018_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1018_run0.bind (run row27686Orientation.signs 18 0x618086b996b8967561756084849381939783867361738073975364539843763287a184a1))).map Grid.toRows)
private def box27686_19_gram1018_run32 : Option (Grid 12) := box27686_19_gram1018_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1018_run32_eq : (box27686_19_gram1018_run0.bind (run row27686Orientation.signs 18 0x618086b996b8967561756084849381939783867361738073975364539843763287a184a1)) = box27686_19_gram1018_run32 := by decide +kernel

private theorem box27686_19_gram1018_run : box27686_19_gram1017_left.bind (run row27686Orientation.signs 50 0x618086b996b8967561756084849381939783867361738073975364539843763287a184a15471637153714371405195416370327043a76175608491749783918381738073765364536472607287a175a184a142a1a4715471637153714371a27170316370) = box27686_19_gram1018_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x618086b996b8967561756084849381939783867361738073975364539843763287a184a15471637153714371405195416370327043a76175608491749783918381738073765364536472607287a175a184a142a1a4715471637153714371a27170316370 box27686_19_gram1018_run0_eq (box27686_19_gram1018_run32_eq)

def box27686_19_gram1018 : Tree 12 := .close 50 0x618086b996b8967561756084849381939783867361738073975364539843763287a184a15471637153714371405195416370327043a76175608491749783918381738073765364536472607287a175a184a142a1a4715471637153714371a27170316370
private theorem box27686_19_gram1018_checked : box27686_19_gram1018.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1017_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1018_run (by decide +kernel)

private def box27686_19_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1017_right.bind (run row27686Orientation.signs 32 0x826186b996b898b696758675617595417621983096b861a597838573827321738073a6539143635287a1857154715371903132708640983043a764a5a6756175527381738073a65364539143607287a175a184a1a4715471a371637153714371407170316370))).map Grid.toRows)
private def box27686_19_gram1019_run0 : Option (Grid 12) := box27686_19_gram1019_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1019_run0_eq : (box27686_19_gram1017_right.bind (run row27686Orientation.signs 32 0x826186b996b898b696758675617595417621983096b861a597838573827321738073a6539143635287a1857154715371903132708640983043a764a5a6756175527381738073a65364539143607287a175a184a1a4715471a371637153714371407170316370)) = box27686_19_gram1019_run0 := by decide +kernel

private def box27686_19_gram1019_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1019_run0.bind (run row27686Orientation.signs 19 0x826186b996b898b696758675617595417621983096b861a597838573827321738073a6539143))).map Grid.toRows)
private def box27686_19_gram1019_run32 : Option (Grid 12) := box27686_19_gram1019_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1019_run32_eq : (box27686_19_gram1019_run0.bind (run row27686Orientation.signs 19 0x826186b996b898b696758675617595417621983096b861a597838573827321738073a6539143)) = box27686_19_gram1019_run32 := by decide +kernel

private theorem box27686_19_gram1019_run : box27686_19_gram1017_right.bind (run row27686Orientation.signs 51 0x826186b996b898b696758675617595417621983096b861a597838573827321738073a6539143635287a1857154715371903132708640983043a764a5a6756175527381738073a65364539143607287a175a184a1a4715471a371637153714371407170316370) = box27686_19_gram1019_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x826186b996b898b696758675617595417621983096b861a597838573827321738073a6539143635287a1857154715371903132708640983043a764a5a6756175527381738073a65364539143607287a175a184a1a4715471a371637153714371407170316370 box27686_19_gram1019_run0_eq (box27686_19_gram1019_run32_eq)

def box27686_19_gram1019 : Tree 12 := .close 51 0x826186b996b898b696758675617595417621983096b861a597838573827321738073a6539143635287a1857154715371903132708640983043a764a5a6756175527381738073a65364539143607287a175a184a1a4715471a371637153714371407170316370
private theorem box27686_19_gram1019_checked : box27686_19_gram1019.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1017_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1019_run (by decide +kernel)

def box27686_19_gram1017 : Tree 12 := .split 22 0x84909830217380737653637287a14051503184a0849032708173a0735073765363726072a371537170313270 1 7 (-29599474226615) box27686_19_gram1018 box27686_19_gram1019
private theorem box27686_19_gram1017_checked : box27686_19_gram1017.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1016_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1017_run box27686_19_gram1017_left_eq box27686_19_gram1017_right_eq box27686_19_gram1018_checked box27686_19_gram1019_checked

private def box27686_19_gram1020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1016_right.bind (run row27686Orientation.signs 32 0xb197b792b18063707692967292a096b8b098a081a971a271983190318640b783978391838173217364536472637287a184a140515031849032709830b3a8b0a8a98384738173a07380735073765363726072a37163715371437170313270))).map Grid.toRows)
private def box27686_19_gram1020_run0 : Option (Grid 12) := box27686_19_gram1020_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1020_run0_eq : (box27686_19_gram1016_right.bind (run row27686Orientation.signs 32 0xb197b792b18063707692967292a096b8b098a081a971a271983190318640b783978391838173217364536472637287a184a140515031849032709830b3a8b0a8a98384738173a07380735073765363726072a37163715371437170313270)) = box27686_19_gram1020_run0 := by decide +kernel

private def box27686_19_gram1020_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1020_run0.bind (run row27686Orientation.signs 15 0xb197b792b18063707692967292a096b8b098a081a971a271983190318640))).map Grid.toRows)
private def box27686_19_gram1020_run32 : Option (Grid 12) := box27686_19_gram1020_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1020_run32_eq : (box27686_19_gram1020_run0.bind (run row27686Orientation.signs 15 0xb197b792b18063707692967292a096b8b098a081a971a271983190318640)) = box27686_19_gram1020_run32 := by decide +kernel

private theorem box27686_19_gram1020_run : box27686_19_gram1016_right.bind (run row27686Orientation.signs 47 0xb197b792b18063707692967292a096b8b098a081a971a271983190318640b783978391838173217364536472637287a184a140515031849032709830b3a8b0a8a98384738173a07380735073765363726072a37163715371437170313270) = box27686_19_gram1020_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xb197b792b18063707692967292a096b8b098a081a971a271983190318640b783978391838173217364536472637287a184a140515031849032709830b3a8b0a8a98384738173a07380735073765363726072a37163715371437170313270 box27686_19_gram1020_run0_eq (box27686_19_gram1020_run32_eq)

private def box27686_19_gram1020_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1020_run32 0 0 1 7 (-29599474226615) false).map Grid.toRows)
private def box27686_19_gram1020_left : Option (Grid 12) := box27686_19_gram1020_leftRows.map Grid.ofRows
private theorem box27686_19_gram1020_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1020_run32 0 0 1 7 (-29599474226615) false = box27686_19_gram1020_left := by decide +kernel

private def box27686_19_gram1020_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1020_run32 0 0 1 7 (-29599474226615) true).map Grid.toRows)
private def box27686_19_gram1020_right : Option (Grid 12) := box27686_19_gram1020_rightRows.map Grid.ofRows
private theorem box27686_19_gram1020_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1020_run32 0 0 1 7 (-29599474226615) true = box27686_19_gram1020_right := by decide +kernel

private def box27686_19_gram1021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1020_left.bind (run row27686Orientation.signs 32 0x80b990b89843b062b28184714371827182a021a0b180b09843a7b297b1976084978391838173a07380736453b7926472607287a184a142a1b781a4715471a3716371437197317031))).map Grid.toRows)
private def box27686_19_gram1021_run0 : Option (Grid 12) := box27686_19_gram1021_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1021_run0_eq : (box27686_19_gram1020_left.bind (run row27686Orientation.signs 32 0x80b990b89843b062b28184714371827182a021a0b180b09843a7b297b1976084978391838173a07380736453b7926472607287a184a142a1b781a4715471a3716371437197317031)) = box27686_19_gram1021_run0 := by decide +kernel

private def box27686_19_gram1021_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1021_run0.bind (run row27686Orientation.signs 4 0x80b990b89843b062))).map Grid.toRows)
private def box27686_19_gram1021_run32 : Option (Grid 12) := box27686_19_gram1021_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1021_run32_eq : (box27686_19_gram1021_run0.bind (run row27686Orientation.signs 4 0x80b990b89843b062)) = box27686_19_gram1021_run32 := by decide +kernel

private theorem box27686_19_gram1021_run : box27686_19_gram1020_left.bind (run row27686Orientation.signs 36 0x80b990b89843b062b28184714371827182a021a0b180b09843a7b297b1976084978391838173a07380736453b7926472607287a184a142a1b781a4715471a3716371437197317031) = box27686_19_gram1021_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x80b990b89843b062b28184714371827182a021a0b180b09843a7b297b1976084978391838173a07380736453b7926472607287a184a142a1b781a4715471a3716371437197317031 box27686_19_gram1021_run0_eq (box27686_19_gram1021_run32_eq)

def box27686_19_gram1021 : Tree 12 := .close 36 0x80b990b89843b062b28184714371827182a021a0b180b09843a7b297b1976084978391838173a07380736453b7926472607287a184a142a1b781a4715471a3716371437197317031
private theorem box27686_19_gram1021_checked : box27686_19_gram1021.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1020_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1021_run (by decide +kernel)

private def box27686_19_gram1022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1020_right.bind (run row27686Orientation.signs 32 0x76217680618086b996b861b8b197b1766175608421736453b79296727632547163715371405198319731503192a0637032708640b19764a5a6756175a9838173a07380735073a65364539143904376929672a072607287a175a184a1b781a971a4715471a371637153714371a271407197317031))).map Grid.toRows)
private def box27686_19_gram1022_run0 : Option (Grid 12) := box27686_19_gram1022_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1022_run0_eq : (box27686_19_gram1020_right.bind (run row27686Orientation.signs 32 0x76217680618086b996b861b8b197b1766175608421736453b79296727632547163715371405198319731503192a0637032708640b19764a5a6756175a9838173a07380735073a65364539143904376929672a072607287a175a184a1b781a971a4715471a371637153714371a271407197317031)) = box27686_19_gram1022_run0 := by decide +kernel

private def box27686_19_gram1022_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1022_run0.bind (run row27686Orientation.signs 26 0x76217680618086b996b861b8b197b1766175608421736453b79296727632547163715371405198319731503192a0637032708640))).map Grid.toRows)
private def box27686_19_gram1022_run32 : Option (Grid 12) := box27686_19_gram1022_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1022_run32_eq : (box27686_19_gram1022_run0.bind (run row27686Orientation.signs 26 0x76217680618086b996b861b8b197b1766175608421736453b79296727632547163715371405198319731503192a0637032708640)) = box27686_19_gram1022_run32 := by decide +kernel

private theorem box27686_19_gram1022_run : box27686_19_gram1020_right.bind (run row27686Orientation.signs 58 0x76217680618086b996b861b8b197b1766175608421736453b79296727632547163715371405198319731503192a0637032708640b19764a5a6756175a9838173a07380735073a65364539143904376929672a072607287a175a184a1b781a971a4715471a371637153714371a271407197317031) = box27686_19_gram1022_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x76217680618086b996b861b8b197b1766175608421736453b79296727632547163715371405198319731503192a0637032708640b19764a5a6756175a9838173a07380735073a65364539143904376929672a072607287a175a184a1b781a971a4715471a371637153714371a271407197317031 box27686_19_gram1022_run0_eq (box27686_19_gram1022_run32_eq)

def box27686_19_gram1022 : Tree 12 := .close 58 0x76217680618086b996b861b8b197b1766175608421736453b79296727632547163715371405198319731503192a0637032708640b19764a5a6756175a9838173a07380735073a65364539143904376929672a072607287a175a184a1b781a971a4715471a371637153714371a271407197317031
private theorem box27686_19_gram1022_checked : box27686_19_gram1022.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1020_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1022_run (by decide +kernel)

def box27686_19_gram1020 : Tree 12 := .split 47 0xb197b792b18063707692967292a096b8b098a081a971a271983190318640b783978391838173217364536472637287a184a140515031849032709830b3a8b0a8a98384738173a07380735073765363726072a37163715371437170313270 1 7 (-29599474226615) box27686_19_gram1021 box27686_19_gram1022
private theorem box27686_19_gram1020_checked : box27686_19_gram1020.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1016_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1020_run box27686_19_gram1020_left_eq box27686_19_gram1020_right_eq box27686_19_gram1021_checked box27686_19_gram1022_checked

def box27686_19_gram1016 : Tree 12 := .split 6 0x54719830807387a175a1a471 3 7 (106379365111458) box27686_19_gram1017 box27686_19_gram1020
private theorem box27686_19_gram1016_checked : box27686_19_gram1016.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1015_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1016_run box27686_19_gram1016_left_eq box27686_19_gram1016_right_eq box27686_19_gram1017_checked box27686_19_gram1020_checked

private def box27686_19_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1015_right.bind (run row27686Orientation.signs 2 0x547175a1))).map Grid.toRows)
private def box27686_19_gram1023_run0 : Option (Grid 12) := box27686_19_gram1023_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1023_run0_eq : (box27686_19_gram1015_right.bind (run row27686Orientation.signs 2 0x547175a1)) = box27686_19_gram1023_run0 := by decide +kernel

private theorem box27686_19_gram1023_run : box27686_19_gram1015_right.bind (run row27686Orientation.signs 2 0x547175a1) = box27686_19_gram1023_run0 :=
  box27686_19_gram1023_run0_eq

private def box27686_19_gram1023_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1023_run0 0 0 3 7 (106379365111458) false).map Grid.toRows)
private def box27686_19_gram1023_left : Option (Grid 12) := box27686_19_gram1023_leftRows.map Grid.ofRows
private theorem box27686_19_gram1023_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1023_run0 0 0 3 7 (106379365111458) false = box27686_19_gram1023_left := by decide +kernel

private def box27686_19_gram1023_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1023_run0 0 0 3 7 (106379365111458) true).map Grid.toRows)
private def box27686_19_gram1023_right : Option (Grid 12) := box27686_19_gram1023_rightRows.map Grid.ofRows
private theorem box27686_19_gram1023_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1023_run0 0 0 3 7 (106379365111458) true = box27686_19_gram1023_right := by decide +kernel

private def box27686_19_gram1024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1023_left.bind (run row27686Orientation.signs 19 0x84a084909830807387a1647240515031632042738173a0735073a0726072a371537170313270))).map Grid.toRows)
private def box27686_19_gram1024_run0 : Option (Grid 12) := box27686_19_gram1024_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1024_run0_eq : (box27686_19_gram1023_left.bind (run row27686Orientation.signs 19 0x84a084909830807387a1647240515031632042738173a0735073a0726072a371537170313270)) = box27686_19_gram1024_run0 := by decide +kernel

private theorem box27686_19_gram1024_run : box27686_19_gram1023_left.bind (run row27686Orientation.signs 19 0x84a084909830807387a1647240515031632042738173a0735073a0726072a371537170313270) = box27686_19_gram1024_run0 :=
  box27686_19_gram1024_run0_eq

private def box27686_19_gram1024_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1024_run0 0 0 1 7 (-29599474226615) false).map Grid.toRows)
private def box27686_19_gram1024_left : Option (Grid 12) := box27686_19_gram1024_leftRows.map Grid.ofRows
private theorem box27686_19_gram1024_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1024_run0 0 0 1 7 (-29599474226615) false = box27686_19_gram1024_left := by decide +kernel

private def box27686_19_gram1024_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1024_run0 0 0 1 7 (-29599474226615) true).map Grid.toRows)
private def box27686_19_gram1024_right : Option (Grid 12) := box27686_19_gram1024_rightRows.map Grid.ofRows
private theorem box27686_19_gram1024_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1024_run0 0 0 1 7 (-29599474226615) true = box27686_19_gram1024_right := by decide +kernel

private def box27686_19_gram1025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1024_left.bind (run row27686Orientation.signs 32 0x98b69675867597839753984387a1857195418541762184a096b861a52173a653984391436352547153714371405163703270864043a752738173a0738073507376536453a072607287a175a184a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_19_gram1025_run0 : Option (Grid 12) := box27686_19_gram1025_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1025_run0_eq : (box27686_19_gram1024_left.bind (run row27686Orientation.signs 32 0x98b69675867597839753984387a1857195418541762184a096b861a52173a653984391436352547153714371405163703270864043a752738173a0738073507376536453a072607287a175a184a1a4715471a3716371537143717031)) = box27686_19_gram1025_run0 := by decide +kernel

private def box27686_19_gram1025_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1025_run0.bind (run row27686Orientation.signs 14 0x98b69675867597839753984387a1857195418541762184a096b861a5))).map Grid.toRows)
private def box27686_19_gram1025_run32 : Option (Grid 12) := box27686_19_gram1025_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1025_run32_eq : (box27686_19_gram1025_run0.bind (run row27686Orientation.signs 14 0x98b69675867597839753984387a1857195418541762184a096b861a5)) = box27686_19_gram1025_run32 := by decide +kernel

private theorem box27686_19_gram1025_run : box27686_19_gram1024_left.bind (run row27686Orientation.signs 46 0x98b69675867597839753984387a1857195418541762184a096b861a52173a653984391436352547153714371405163703270864043a752738173a0738073507376536453a072607287a175a184a1a4715471a3716371537143717031) = box27686_19_gram1025_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x98b69675867597839753984387a1857195418541762184a096b861a52173a653984391436352547153714371405163703270864043a752738173a0738073507376536453a072607287a175a184a1a4715471a3716371537143717031 box27686_19_gram1025_run0_eq (box27686_19_gram1025_run32_eq)

def box27686_19_gram1025 : Tree 12 := .close 46 0x98b69675867597839753984387a1857195418541762184a096b861a52173a653984391436352547153714371405163703270864043a752738173a0738073507376536453a072607287a175a184a1a4715471a3716371537143717031
private theorem box27686_19_gram1025_checked : box27686_19_gram1025.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1024_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1025_run (by decide +kernel)

private def box27686_19_gram1026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1024_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759783857387a195417621983096b861a5817321738073a6539143635287a1547153716370327086405273817376536453607287a175a184a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_19_gram1026_run0 : Option (Grid 12) := box27686_19_gram1026_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1026_run0_eq : (box27686_19_gram1024_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759783857387a195417621983096b861a5817321738073a6539143635287a1547153716370327086405273817376536453607287a175a184a1a4715471a3716371537143717031)) = box27686_19_gram1026_run0 := by decide +kernel

private def box27686_19_gram1026_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1026_run0.bind (run row27686Orientation.signs 8 0x86b996b898b6967586759783857387a1))).map Grid.toRows)
private def box27686_19_gram1026_run32 : Option (Grid 12) := box27686_19_gram1026_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1026_run32_eq : (box27686_19_gram1026_run0.bind (run row27686Orientation.signs 8 0x86b996b898b6967586759783857387a1)) = box27686_19_gram1026_run32 := by decide +kernel

private theorem box27686_19_gram1026_run : box27686_19_gram1024_right.bind (run row27686Orientation.signs 40 0x86b996b898b6967586759783857387a195417621983096b861a5817321738073a6539143635287a1547153716370327086405273817376536453607287a175a184a1a4715471a3716371537143717031) = box27686_19_gram1026_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x86b996b898b6967586759783857387a195417621983096b861a5817321738073a6539143635287a1547153716370327086405273817376536453607287a175a184a1a4715471a3716371537143717031 box27686_19_gram1026_run0_eq (box27686_19_gram1026_run32_eq)

def box27686_19_gram1026 : Tree 12 := .close 40 0x86b996b898b6967586759783857387a195417621983096b861a5817321738073a6539143635287a1547153716370327086405273817376536453607287a175a184a1a4715471a3716371537143717031
private theorem box27686_19_gram1026_checked : box27686_19_gram1026.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1024_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1026_run (by decide +kernel)

def box27686_19_gram1024 : Tree 12 := .split 19 0x84a084909830807387a1647240515031632042738173a0735073a0726072a371537170313270 1 7 (-29599474226615) box27686_19_gram1025 box27686_19_gram1026
private theorem box27686_19_gram1024_checked : box27686_19_gram1024.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1023_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1024_run box27686_19_gram1024_left_eq box27686_19_gram1024_right_eq box27686_19_gram1025_checked box27686_19_gram1026_checked

private def box27686_19_gram1027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1023_right.bind (run row27686Orientation.signs 21 0x6472405184a0849098306320427381732173807387a150a1405132708173a0735073a0726072a3717031))).map Grid.toRows)
private def box27686_19_gram1027_run0 : Option (Grid 12) := box27686_19_gram1027_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1027_run0_eq : (box27686_19_gram1023_right.bind (run row27686Orientation.signs 21 0x6472405184a0849098306320427381732173807387a150a1405132708173a0735073a0726072a3717031)) = box27686_19_gram1027_run0 := by decide +kernel

private theorem box27686_19_gram1027_run : box27686_19_gram1023_right.bind (run row27686Orientation.signs 21 0x6472405184a0849098306320427381732173807387a150a1405132708173a0735073a0726072a3717031) = box27686_19_gram1027_run0 :=
  box27686_19_gram1027_run0_eq

private def box27686_19_gram1027_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1027_run0 0 0 1 7 (-29599474226615) false).map Grid.toRows)
private def box27686_19_gram1027_left : Option (Grid 12) := box27686_19_gram1027_leftRows.map Grid.ofRows
private theorem box27686_19_gram1027_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1027_run0 0 0 1 7 (-29599474226615) false = box27686_19_gram1027_left := by decide +kernel

private def box27686_19_gram1027_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1027_run0 0 0 1 7 (-29599474226615) true).map Grid.toRows)
private def box27686_19_gram1027_right : Option (Grid 12) := box27686_19_gram1027_rightRows.map Grid.ofRows
private theorem box27686_19_gram1027_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1027_run0 0 0 1 7 (-29599474226615) true = box27686_19_gram1027_right := by decide +kernel

private def box27686_19_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1027_left.bind (run row27686Orientation.signs 32 0x7362634276326432637176806480637086b996b860848493427380736453984376929672635287a152a1547153714371527140519731503184a092a021a063703270a940864043a742a732a7a98397838173a07380737653645391436472a072607287a175a184a142a1a4715471a371637153714371a2717031))).map Grid.toRows)
private def box27686_19_gram1028_run0 : Option (Grid 12) := box27686_19_gram1028_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1028_run0_eq : (box27686_19_gram1027_left.bind (run row27686Orientation.signs 32 0x7362634276326432637176806480637086b996b860848493427380736453984376929672635287a152a1547153714371527140519731503184a092a021a063703270a940864043a742a732a7a98397838173a07380737653645391436472a072607287a175a184a142a1a4715471a371637153714371a2717031)) = box27686_19_gram1028_run0 := by decide +kernel

private def box27686_19_gram1028_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1028_run0.bind (run row27686Orientation.signs 29 0x7362634276326432637176806480637086b996b860848493427380736453984376929672635287a152a1547153714371527140519731503184a0))).map Grid.toRows)
private def box27686_19_gram1028_run32 : Option (Grid 12) := box27686_19_gram1028_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1028_run32_eq : (box27686_19_gram1028_run0.bind (run row27686Orientation.signs 29 0x7362634276326432637176806480637086b996b860848493427380736453984376929672635287a152a1547153714371527140519731503184a0)) = box27686_19_gram1028_run32 := by decide +kernel

private theorem box27686_19_gram1028_run : box27686_19_gram1027_left.bind (run row27686Orientation.signs 61 0x7362634276326432637176806480637086b996b860848493427380736453984376929672635287a152a1547153714371527140519731503184a092a021a063703270a940864043a742a732a7a98397838173a07380737653645391436472a072607287a175a184a142a1a4715471a371637153714371a2717031) = box27686_19_gram1028_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x7362634276326432637176806480637086b996b860848493427380736453984376929672635287a152a1547153714371527140519731503184a092a021a063703270a940864043a742a732a7a98397838173a07380737653645391436472a072607287a175a184a142a1a4715471a371637153714371a2717031 box27686_19_gram1028_run0_eq (box27686_19_gram1028_run32_eq)

def box27686_19_gram1028 : Tree 12 := .close 61 0x7362634276326432637176806480637086b996b860848493427380736453984376929672635287a152a1547153714371527140519731503184a092a021a063703270a940864043a742a732a7a98397838173a07380737653645391436472a072607287a175a184a142a1a4715471a371637153714371a2717031
private theorem box27686_19_gram1028_checked : box27686_19_gram1028.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1027_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1028_run (by decide +kernel)

private def box27686_19_gram1029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1027_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759783857385719541762196b821a761a52173a653635287a154715371a27121a0637032708640983032a752738173a07380737653645391439043a072607287a175a184a1a4715471a371637153714371a2717031))).map Grid.toRows)
private def box27686_19_gram1029_run0 : Option (Grid 12) := box27686_19_gram1029_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1029_run0_eq : (box27686_19_gram1027_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759783857385719541762196b821a761a52173a653635287a154715371a27121a0637032708640983032a752738173a07380737653645391439043a072607287a175a184a1a4715471a371637153714371a2717031)) = box27686_19_gram1029_run0 := by decide +kernel

private def box27686_19_gram1029_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1029_run0.bind (run row27686Orientation.signs 15 0x86b996b898b6967586759783857385719541762196b821a761a52173a653))).map Grid.toRows)
private def box27686_19_gram1029_run32 : Option (Grid 12) := box27686_19_gram1029_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1029_run32_eq : (box27686_19_gram1029_run0.bind (run row27686Orientation.signs 15 0x86b996b898b6967586759783857385719541762196b821a761a52173a653)) = box27686_19_gram1029_run32 := by decide +kernel

private theorem box27686_19_gram1029_run : box27686_19_gram1027_right.bind (run row27686Orientation.signs 47 0x86b996b898b6967586759783857385719541762196b821a761a52173a653635287a154715371a27121a0637032708640983032a752738173a07380737653645391439043a072607287a175a184a1a4715471a371637153714371a2717031) = box27686_19_gram1029_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x86b996b898b6967586759783857385719541762196b821a761a52173a653635287a154715371a27121a0637032708640983032a752738173a07380737653645391439043a072607287a175a184a1a4715471a371637153714371a2717031 box27686_19_gram1029_run0_eq (box27686_19_gram1029_run32_eq)

def box27686_19_gram1029 : Tree 12 := .close 47 0x86b996b898b6967586759783857385719541762196b821a761a52173a653635287a154715371a27121a0637032708640983032a752738173a07380737653645391439043a072607287a175a184a1a4715471a371637153714371a2717031
private theorem box27686_19_gram1029_checked : box27686_19_gram1029.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1027_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1029_run (by decide +kernel)

def box27686_19_gram1027 : Tree 12 := .split 21 0x6472405184a0849098306320427381732173807387a150a1405132708173a0735073a0726072a3717031 1 7 (-29599474226615) box27686_19_gram1028 box27686_19_gram1029
private theorem box27686_19_gram1027_checked : box27686_19_gram1027.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1023_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1027_run box27686_19_gram1027_left_eq box27686_19_gram1027_right_eq box27686_19_gram1028_checked box27686_19_gram1029_checked

def box27686_19_gram1023 : Tree 12 := .split 2 0x547175a1 3 7 (106379365111458) box27686_19_gram1024 box27686_19_gram1027
private theorem box27686_19_gram1023_checked : box27686_19_gram1023.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1015_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1023_run box27686_19_gram1023_left_eq box27686_19_gram1023_right_eq box27686_19_gram1024_checked box27686_19_gram1027_checked

def box27686_19_gram1015 : Tree 12 := .split 4 0x9143437176517031 1 10 (81242858479228) box27686_19_gram1016 box27686_19_gram1023
theorem box27686_19_gram1015_checked : box27686_19_gram1015.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1011_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1015_run box27686_19_gram1015_left_eq box27686_19_gram1015_right_eq box27686_19_gram1016_checked box27686_19_gram1023_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
