module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box08.Bounds

/-! # Gram checks for row 27658 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_8_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram104_right.bind (run row27658Orientation.signs 6 0x213076535471973132707310))).map Grid.toRows)
private def box27658_8_gram120_run0 : Option (Grid 12) := box27658_8_gram120_run0Rows.map Grid.ofRows
private theorem box27658_8_gram120_run0_eq : (box27658_8_gram104_right.bind (run row27658Orientation.signs 6 0x213076535471973132707310)) = box27658_8_gram120_run0 := by decide +kernel

private theorem box27658_8_gram120_run : box27658_8_gram104_right.bind (run row27658Orientation.signs 6 0x213076535471973132707310) = box27658_8_gram120_run0 :=
  box27658_8_gram120_run0_eq

private def box27658_8_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram120_run0 0 0 0 7 (101921112011968) false).map Grid.toRows)
private def box27658_8_gram120_left : Option (Grid 12) := box27658_8_gram120_leftRows.map Grid.ofRows
private theorem box27658_8_gram120_left_eq : splitChild? row27658Orientation.signs box27658_8_gram120_run0 0 0 0 7 (101921112011968) false = box27658_8_gram120_left := by decide +kernel

private def box27658_8_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram120_run0 0 0 0 7 (101921112011968) true).map Grid.toRows)
private def box27658_8_gram120_right : Option (Grid 12) := box27658_8_gram120_rightRows.map Grid.ofRows
private theorem box27658_8_gram120_right_eq : splitChild? row27658Orientation.signs box27658_8_gram120_run0 0 0 0 7 (101921112011968) true = box27658_8_gram120_right := by decide +kernel

private def box27658_8_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram120_left.bind (run row27658Orientation.signs 23 0xb6909540619760527632b2815071b1709740b2403210b0845074b083807376538271427140714251327021707310))).map Grid.toRows)
private def box27658_8_gram121_run0 : Option (Grid 12) := box27658_8_gram121_run0Rows.map Grid.ofRows
private theorem box27658_8_gram121_run0_eq : (box27658_8_gram120_left.bind (run row27658Orientation.signs 23 0xb6909540619760527632b2815071b1709740b2403210b0845074b083807376538271427140714251327021707310)) = box27658_8_gram121_run0 := by decide +kernel

private theorem box27658_8_gram121_run : box27658_8_gram120_left.bind (run row27658Orientation.signs 23 0xb6909540619760527632b2815071b1709740b2403210b0845074b083807376538271427140714251327021707310) = box27658_8_gram121_run0 :=
  box27658_8_gram121_run0_eq

private def box27658_8_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram121_run0 0 0 1 7 (-74229032745759) false).map Grid.toRows)
private def box27658_8_gram121_left : Option (Grid 12) := box27658_8_gram121_leftRows.map Grid.ofRows
private theorem box27658_8_gram121_left_eq : splitChild? row27658Orientation.signs box27658_8_gram121_run0 0 0 1 7 (-74229032745759) false = box27658_8_gram121_left := by decide +kernel

private def box27658_8_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram121_run0 0 0 1 7 (-74229032745759) true).map Grid.toRows)
private def box27658_8_gram121_right : Option (Grid 12) := box27658_8_gram121_rightRows.map Grid.ofRows
private theorem box27658_8_gram121_right_eq : splitChild? row27658Orientation.signs box27658_8_gram121_run0 0 0 1 7 (-74229032745759) true = box27658_8_gram121_right := by decide +kernel

private def box27658_8_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram121_left.bind (run row27658Orientation.signs 32 0x21b8b296b1a59265a1658193a1b291b2b1826152b521984065bab587b187b296a26585718471b721b62165ba6197b296b284b184917481939253b62182709840b7409740b5409540531032106197b296b284b184b0848073925376326132847154718271527142718071507140715321b170917021707310))).map Grid.toRows)
private def box27658_8_gram122_run0 : Option (Grid 12) := box27658_8_gram122_run0Rows.map Grid.ofRows
private theorem box27658_8_gram122_run0_eq : (box27658_8_gram121_left.bind (run row27658Orientation.signs 32 0x21b8b296b1a59265a1658193a1b291b2b1826152b521984065bab587b187b296a26585718471b721b62165ba6197b296b284b184917481939253b62182709840b7409740b5409540531032106197b296b284b184b0848073925376326132847154718271527142718071507140715321b170917021707310)) = box27658_8_gram122_run0 := by decide +kernel

private def box27658_8_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram122_run0.bind (run row27658Orientation.signs 28 0x21b8b296b1a59265a1658193a1b291b2b1826152b521984065bab587b187b296a26585718471b721b62165ba6197b296b284b18491748193))).map Grid.toRows)
private def box27658_8_gram122_run32 : Option (Grid 12) := box27658_8_gram122_run32Rows.map Grid.ofRows
private theorem box27658_8_gram122_run32_eq : (box27658_8_gram122_run0.bind (run row27658Orientation.signs 28 0x21b8b296b1a59265a1658193a1b291b2b1826152b521984065bab587b187b296a26585718471b721b62165ba6197b296b284b18491748193)) = box27658_8_gram122_run32 := by decide +kernel

private theorem box27658_8_gram122_run : box27658_8_gram121_left.bind (run row27658Orientation.signs 60 0x21b8b296b1a59265a1658193a1b291b2b1826152b521984065bab587b187b296a26585718471b721b62165ba6197b296b284b184917481939253b62182709840b7409740b5409540531032106197b296b284b184b0848073925376326132847154718271527142718071507140715321b170917021707310) = box27658_8_gram122_run32 :=
  run_from_eq row27658Orientation.signs 32 28 0x21b8b296b1a59265a1658193a1b291b2b1826152b521984065bab587b187b296a26585718471b721b62165ba6197b296b284b184917481939253b62182709840b7409740b5409540531032106197b296b284b184b0848073925376326132847154718271527142718071507140715321b170917021707310 box27658_8_gram122_run0_eq (box27658_8_gram122_run32_eq)

def box27658_8_gram122 : Tree 12 := .close 60 0x21b8b296b1a59265a1658193a1b291b2b1826152b521984065bab587b187b296a26585718471b721b62165ba6197b296b284b184917481939253b62182709840b7409740b5409540531032106197b296b284b184b0848073925376326132847154718271527142718071507140715321b170917021707310
private theorem box27658_8_gram122_checked : box27658_8_gram122.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram121_left = true :=
  Tree.checkToFrom_close_eq box27658_8_gram122_run (by decide +kernel)

private def box27658_8_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram121_right.bind (run row27658Orientation.signs 32 0x108381b2807282b1b2818271b296b1849253813284718271b621b170954053103210b296b284b084807392538132613284715471827152714271507140715321327021707310))).map Grid.toRows)
private def box27658_8_gram123_run0 : Option (Grid 12) := box27658_8_gram123_run0Rows.map Grid.ofRows
private theorem box27658_8_gram123_run0_eq : (box27658_8_gram121_right.bind (run row27658Orientation.signs 32 0x108381b2807282b1b2818271b296b1849253813284718271b621b170954053103210b296b284b084807392538132613284715471827152714271507140715321327021707310)) = box27658_8_gram123_run0 := by decide +kernel

private def box27658_8_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram123_run0.bind (run row27658Orientation.signs 3 0x108381b28072))).map Grid.toRows)
private def box27658_8_gram123_run32 : Option (Grid 12) := box27658_8_gram123_run32Rows.map Grid.ofRows
private theorem box27658_8_gram123_run32_eq : (box27658_8_gram123_run0.bind (run row27658Orientation.signs 3 0x108381b28072)) = box27658_8_gram123_run32 := by decide +kernel

private theorem box27658_8_gram123_run : box27658_8_gram121_right.bind (run row27658Orientation.signs 35 0x108381b2807282b1b2818271b296b1849253813284718271b621b170954053103210b296b284b084807392538132613284715471827152714271507140715321327021707310) = box27658_8_gram123_run32 :=
  run_from_eq row27658Orientation.signs 32 3 0x108381b2807282b1b2818271b296b1849253813284718271b621b170954053103210b296b284b084807392538132613284715471827152714271507140715321327021707310 box27658_8_gram123_run0_eq (box27658_8_gram123_run32_eq)

def box27658_8_gram123 : Tree 12 := .close 35 0x108381b2807282b1b2818271b296b1849253813284718271b621b170954053103210b296b284b084807392538132613284715471827152714271507140715321327021707310
private theorem box27658_8_gram123_checked : box27658_8_gram123.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram121_right = true :=
  Tree.checkToFrom_close_eq box27658_8_gram123_run (by decide +kernel)

def box27658_8_gram121 : Tree 12 := .split 23 0xb6909540619760527632b2815071b1709740b2403210b0845074b083807376538271427140714251327021707310 1 7 (-74229032745759) box27658_8_gram122 box27658_8_gram123
private theorem box27658_8_gram121_checked : box27658_8_gram121.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram120_left = true :=
  Tree.checkToFrom_split_eq box27658_8_gram121_run box27658_8_gram121_left_eq box27658_8_gram121_right_eq box27658_8_gram122_checked box27658_8_gram123_checked

private def box27658_8_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram120_right.bind (run row27658Orientation.signs 25 0xb281b290927097409540b08450748271407142314031b170217043502130b084b08380738672763243718071507132707310))).map Grid.toRows)
private def box27658_8_gram124_run0 : Option (Grid 12) := box27658_8_gram124_run0Rows.map Grid.ofRows
private theorem box27658_8_gram124_run0_eq : (box27658_8_gram120_right.bind (run row27658Orientation.signs 25 0xb281b290927097409540b08450748271407142314031b170217043502130b084b08380738672763243718071507132707310)) = box27658_8_gram124_run0 := by decide +kernel

private theorem box27658_8_gram124_run : box27658_8_gram120_right.bind (run row27658Orientation.signs 25 0xb281b290927097409540b08450748271407142314031b170217043502130b084b08380738672763243718071507132707310) = box27658_8_gram124_run0 :=
  box27658_8_gram124_run0_eq

private def box27658_8_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram124_run0 0 0 1 7 (-74229032745759) false).map Grid.toRows)
private def box27658_8_gram124_left : Option (Grid 12) := box27658_8_gram124_leftRows.map Grid.ofRows
private theorem box27658_8_gram124_left_eq : splitChild? row27658Orientation.signs box27658_8_gram124_run0 0 0 1 7 (-74229032745759) false = box27658_8_gram124_left := by decide +kernel

private def box27658_8_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram124_run0 0 0 1 7 (-74229032745759) true).map Grid.toRows)
private def box27658_8_gram124_right : Option (Grid 12) := box27658_8_gram124_rightRows.map Grid.ofRows
private theorem box27658_8_gram124_right_eq : splitChild? row27658Orientation.signs box27658_8_gram124_run0 0 0 1 7 (-74229032745759) true = box27658_8_gram124_right := by decide +kernel

private def box27658_8_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram124_left.bind (run row27658Orientation.signs 18 0x98409540b38490534350b54095405310b084617380738471547152718071507140717310))).map Grid.toRows)
private def box27658_8_gram125_run0 : Option (Grid 12) := box27658_8_gram125_run0Rows.map Grid.ofRows
private theorem box27658_8_gram125_run0_eq : (box27658_8_gram124_left.bind (run row27658Orientation.signs 18 0x98409540b38490534350b54095405310b084617380738471547152718071507140717310)) = box27658_8_gram125_run0 := by decide +kernel

private theorem box27658_8_gram125_run : box27658_8_gram124_left.bind (run row27658Orientation.signs 18 0x98409540b38490534350b54095405310b084617380738471547152718071507140717310) = box27658_8_gram125_run0 :=
  box27658_8_gram125_run0_eq

private def box27658_8_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram125_run0 0 0 0 7 (107613260412959) false).map Grid.toRows)
private def box27658_8_gram125_left : Option (Grid 12) := box27658_8_gram125_leftRows.map Grid.ofRows
private theorem box27658_8_gram125_left_eq : splitChild? row27658Orientation.signs box27658_8_gram125_run0 0 0 0 7 (107613260412959) false = box27658_8_gram125_left := by decide +kernel

private def box27658_8_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram125_run0 0 0 0 7 (107613260412959) true).map Grid.toRows)
private def box27658_8_gram125_right : Option (Grid 12) := box27658_8_gram125_rightRows.map Grid.ofRows
private theorem box27658_8_gram125_right_eq : splitChild? row27658Orientation.signs box27658_8_gram125_run0 0 0 0 7 (107613260412959) true = box27658_8_gram125_right := by decide +kernel

private def box27658_8_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram125_left.bind (run row27658Orientation.signs 31 0x21b8b296b184b683925381328471b62186215321827086b9b296b384b2849873b673827380739253763281326132437142703270b1702170b74097407310))).map Grid.toRows)
private def box27658_8_gram126_run0 : Option (Grid 12) := box27658_8_gram126_run0Rows.map Grid.ofRows
private theorem box27658_8_gram126_run0_eq : (box27658_8_gram125_left.bind (run row27658Orientation.signs 31 0x21b8b296b184b683925381328471b62186215321827086b9b296b384b2849873b673827380739253763281326132437142703270b1702170b74097407310)) = box27658_8_gram126_run0 := by decide +kernel

private theorem box27658_8_gram126_run : box27658_8_gram125_left.bind (run row27658Orientation.signs 31 0x21b8b296b184b683925381328471b62186215321827086b9b296b384b2849873b673827380739253763281326132437142703270b1702170b74097407310) = box27658_8_gram126_run0 :=
  box27658_8_gram126_run0_eq

def box27658_8_gram126 : Tree 12 := .close 31 0x21b8b296b184b683925381328471b62186215321827086b9b296b384b2849873b673827380739253763281326132437142703270b1702170b74097407310
private theorem box27658_8_gram126_checked : box27658_8_gram126.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram125_left = true :=
  Tree.checkToFrom_close_eq box27658_8_gram126_run (by decide +kernel)

private def box27658_8_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram125_right.bind (run row27658Orientation.signs 32 0x956252616150954065ba6097b587b5a6b796b6839253905365328571b321532197409540813065ba86b9b296b284b1849873b67386738073925390537632813261328271527142718071507140718621532198703270b1702170b74097407310))).map Grid.toRows)
private def box27658_8_gram127_run0 : Option (Grid 12) := box27658_8_gram127_run0Rows.map Grid.ofRows
private theorem box27658_8_gram127_run0_eq : (box27658_8_gram125_right.bind (run row27658Orientation.signs 32 0x956252616150954065ba6097b587b5a6b796b6839253905365328571b321532197409540813065ba86b9b296b284b1849873b67386738073925390537632813261328271527142718071507140718621532198703270b1702170b74097407310)) = box27658_8_gram127_run0 := by decide +kernel

private def box27658_8_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram127_run0.bind (run row27658Orientation.signs 16 0x956252616150954065ba6097b587b5a6b796b6839253905365328571b3215321))).map Grid.toRows)
private def box27658_8_gram127_run32 : Option (Grid 12) := box27658_8_gram127_run32Rows.map Grid.ofRows
private theorem box27658_8_gram127_run32_eq : (box27658_8_gram127_run0.bind (run row27658Orientation.signs 16 0x956252616150954065ba6097b587b5a6b796b6839253905365328571b3215321)) = box27658_8_gram127_run32 := by decide +kernel

private theorem box27658_8_gram127_run : box27658_8_gram125_right.bind (run row27658Orientation.signs 48 0x956252616150954065ba6097b587b5a6b796b6839253905365328571b321532197409540813065ba86b9b296b284b1849873b67386738073925390537632813261328271527142718071507140718621532198703270b1702170b74097407310) = box27658_8_gram127_run32 :=
  run_from_eq row27658Orientation.signs 32 16 0x956252616150954065ba6097b587b5a6b796b6839253905365328571b321532197409540813065ba86b9b296b284b1849873b67386738073925390537632813261328271527142718071507140718621532198703270b1702170b74097407310 box27658_8_gram127_run0_eq (box27658_8_gram127_run32_eq)

def box27658_8_gram127 : Tree 12 := .close 48 0x956252616150954065ba6097b587b5a6b796b6839253905365328571b321532197409540813065ba86b9b296b284b1849873b67386738073925390537632813261328271527142718071507140718621532198703270b1702170b74097407310
private theorem box27658_8_gram127_checked : box27658_8_gram127.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram125_right = true :=
  Tree.checkToFrom_close_eq box27658_8_gram127_run (by decide +kernel)

def box27658_8_gram125 : Tree 12 := .split 18 0x98409540b38490534350b54095405310b084617380738471547152718071507140717310 0 7 (107613260412959) box27658_8_gram126 box27658_8_gram127
private theorem box27658_8_gram125_checked : box27658_8_gram125.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram124_left = true :=
  Tree.checkToFrom_split_eq box27658_8_gram125_run box27658_8_gram125_left_eq box27658_8_gram125_right_eq box27658_8_gram126_checked box27658_8_gram127_checked

private def box27658_8_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram124_right.bind (run row27658Orientation.signs 32 0x321032b821b8b397b387b2969265b174819391b2b1828271b72165bab587b187b2969265819392538571b721b6219840954065bab296b1849174819392539053b6219840974095406197b296b1849174b673925390536132b170b7409740b54095405310b3976197b284b08480739053763284715471827152714271507140715321327021707310))).map Grid.toRows)
private def box27658_8_gram128_run0 : Option (Grid 12) := box27658_8_gram128_run0Rows.map Grid.ofRows
private theorem box27658_8_gram128_run0_eq : (box27658_8_gram124_right.bind (run row27658Orientation.signs 32 0x321032b821b8b397b387b2969265b174819391b2b1828271b72165bab587b187b2969265819392538571b721b6219840954065bab296b1849174819392539053b6219840974095406197b296b1849174b673925390536132b170b7409740b54095405310b3976197b284b08480739053763284715471827152714271507140715321327021707310)) = box27658_8_gram128_run0 := by decide +kernel

private def box27658_8_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram128_run0.bind (run row27658Orientation.signs 32 0x321032b821b8b397b387b2969265b174819391b2b1828271b72165bab587b187b2969265819392538571b721b6219840954065bab296b1849174819392539053b621984097409540))).map Grid.toRows)
private def box27658_8_gram128_run32 : Option (Grid 12) := box27658_8_gram128_run32Rows.map Grid.ofRows
private theorem box27658_8_gram128_run32_eq : (box27658_8_gram128_run0.bind (run row27658Orientation.signs 32 0x321032b821b8b397b387b2969265b174819391b2b1828271b72165bab587b187b2969265819392538571b721b6219840954065bab296b1849174819392539053b621984097409540)) = box27658_8_gram128_run32 := by decide +kernel

private def box27658_8_gram128_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram128_run32.bind (run row27658Orientation.signs 4 0x321032b821b8b397))).map Grid.toRows)
private def box27658_8_gram128_run64 : Option (Grid 12) := box27658_8_gram128_run64Rows.map Grid.ofRows
private theorem box27658_8_gram128_run64_eq : (box27658_8_gram128_run32.bind (run row27658Orientation.signs 4 0x321032b821b8b397)) = box27658_8_gram128_run64 := by decide +kernel

private theorem box27658_8_gram128_run : box27658_8_gram124_right.bind (run row27658Orientation.signs 68 0x321032b821b8b397b387b2969265b174819391b2b1828271b72165bab587b187b2969265819392538571b721b6219840954065bab296b1849174819392539053b6219840974095406197b296b1849174b673925390536132b170b7409740b54095405310b3976197b284b08480739053763284715471827152714271507140715321327021707310) = box27658_8_gram128_run64 :=
  run_from_eq row27658Orientation.signs 32 36 0x321032b821b8b397b387b2969265b174819391b2b1828271b72165bab587b187b2969265819392538571b721b6219840954065bab296b1849174819392539053b6219840974095406197b296b1849174b673925390536132b170b7409740b54095405310b3976197b284b08480739053763284715471827152714271507140715321327021707310 box27658_8_gram128_run0_eq (run_from_eq row27658Orientation.signs 32 4 0x321032b821b8b397b387b2969265b174819391b2b1828271b72165bab587b187b2969265819392538571b721b6219840954065bab296b1849174819392539053b621984097409540 box27658_8_gram128_run32_eq (box27658_8_gram128_run64_eq))

def box27658_8_gram128 : Tree 12 := .close 68 0x321032b821b8b397b387b2969265b174819391b2b1828271b72165bab587b187b2969265819392538571b721b6219840954065bab296b1849174819392539053b6219840974095406197b296b1849174b673925390536132b170b7409740b54095405310b3976197b284b08480739053763284715471827152714271507140715321327021707310
private theorem box27658_8_gram128_checked : box27658_8_gram128.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram124_right = true :=
  Tree.checkToFrom_close_eq box27658_8_gram128_run (by decide +kernel)

def box27658_8_gram124 : Tree 12 := .split 25 0xb281b290927097409540b08450748271407142314031b170217043502130b084b08380738672763243718071507132707310 1 7 (-74229032745759) box27658_8_gram125 box27658_8_gram128
private theorem box27658_8_gram124_checked : box27658_8_gram124.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram120_right = true :=
  Tree.checkToFrom_split_eq box27658_8_gram124_run box27658_8_gram124_left_eq box27658_8_gram124_right_eq box27658_8_gram125_checked box27658_8_gram128_checked

def box27658_8_gram120 : Tree 12 := .split 6 0x213076535471973132707310 0 7 (101921112011968) box27658_8_gram121 box27658_8_gram124
theorem box27658_8_gram120_checked : box27658_8_gram120.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram104_right = true :=
  Tree.checkToFrom_split_eq box27658_8_gram120_run box27658_8_gram120_left_eq box27658_8_gram120_right_eq box27658_8_gram121_checked box27658_8_gram124_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
