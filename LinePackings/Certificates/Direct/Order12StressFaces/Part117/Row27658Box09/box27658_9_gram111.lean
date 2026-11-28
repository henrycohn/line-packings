module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.Bounds

/-! # Gram checks for row 27658 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_9_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram110_left.bind (run row27658Orientation.signs 6 0xb38497539540547180715071))).map Grid.toRows)
private def box27658_9_gram111_run0 : Option (Grid 12) := box27658_9_gram111_run0Rows.map Grid.ofRows
private theorem box27658_9_gram111_run0_eq : (box27658_9_gram110_left.bind (run row27658Orientation.signs 6 0xb38497539540547180715071)) = box27658_9_gram111_run0 := by decide +kernel

private theorem box27658_9_gram111_run : box27658_9_gram110_left.bind (run row27658Orientation.signs 6 0xb38497539540547180715071) = box27658_9_gram111_run0 :=
  box27658_9_gram111_run0_eq

private def box27658_9_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram111_run0 0 0 0 7 (102154704173667) false).map Grid.toRows)
private def box27658_9_gram111_left : Option (Grid 12) := box27658_9_gram111_leftRows.map Grid.ofRows
private theorem box27658_9_gram111_left_eq : splitChild? row27658Orientation.signs box27658_9_gram111_run0 0 0 0 7 (102154704173667) false = box27658_9_gram111_left := by decide +kernel

private def box27658_9_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram111_run0 0 0 0 7 (102154704173667) true).map Grid.toRows)
private def box27658_9_gram111_right : Option (Grid 12) := box27658_9_gram111_rightRows.map Grid.ofRows
private theorem box27658_9_gram111_right_eq : splitChild? row27658Orientation.signs box27658_9_gram111_run0 0 0 0 7 (102154704173667) true = box27658_9_gram111_right := by decide +kernel

private def box27658_9_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram111_left.bind (run row27658Orientation.signs 18 0xb193b384b29092704350974091402130b0845074b0838073765342534371407132707310))).map Grid.toRows)
private def box27658_9_gram112_run0 : Option (Grid 12) := box27658_9_gram112_run0Rows.map Grid.ofRows
private theorem box27658_9_gram112_run0_eq : (box27658_9_gram111_left.bind (run row27658Orientation.signs 18 0xb193b384b29092704350974091402130b0845074b0838073765342534371407132707310)) = box27658_9_gram112_run0 := by decide +kernel

private theorem box27658_9_gram112_run : box27658_9_gram111_left.bind (run row27658Orientation.signs 18 0xb193b384b29092704350974091402130b0845074b0838073765342534371407132707310) = box27658_9_gram112_run0 :=
  box27658_9_gram112_run0_eq

private def box27658_9_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram112_run0 0 0 1 7 (-86261435337567) false).map Grid.toRows)
private def box27658_9_gram112_left : Option (Grid 12) := box27658_9_gram112_leftRows.map Grid.ofRows
private theorem box27658_9_gram112_left_eq : splitChild? row27658Orientation.signs box27658_9_gram112_run0 0 0 1 7 (-86261435337567) false = box27658_9_gram112_left := by decide +kernel

private def box27658_9_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram112_run0 0 0 1 7 (-86261435337567) true).map Grid.toRows)
private def box27658_9_gram112_right : Option (Grid 12) := box27658_9_gram112_rightRows.map Grid.ofRows
private theorem box27658_9_gram112_right_eq : splitChild? row27658Orientation.signs box27658_9_gram112_run0 0 0 1 7 (-86261435337567) true = box27658_9_gram112_right := by decide +kernel

private def box27658_9_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram112_left.bind (run row27658Orientation.signs 20 0x954090539540b3849053b281534143509540b0848073847154718271527180715071407121707310))).map Grid.toRows)
private def box27658_9_gram113_run0 : Option (Grid 12) := box27658_9_gram113_run0Rows.map Grid.ofRows
private theorem box27658_9_gram113_run0_eq : (box27658_9_gram112_left.bind (run row27658Orientation.signs 20 0x954090539540b3849053b281534143509540b0848073847154718271527180715071407121707310)) = box27658_9_gram113_run0 := by decide +kernel

private theorem box27658_9_gram113_run : box27658_9_gram112_left.bind (run row27658Orientation.signs 20 0x954090539540b3849053b281534143509540b0848073847154718271527180715071407121707310) = box27658_9_gram113_run0 :=
  box27658_9_gram113_run0_eq

private def box27658_9_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram113_run0 0 0 0 7 (96523468651399) false).map Grid.toRows)
private def box27658_9_gram113_left : Option (Grid 12) := box27658_9_gram113_leftRows.map Grid.ofRows
private theorem box27658_9_gram113_left_eq : splitChild? row27658Orientation.signs box27658_9_gram113_run0 0 0 0 7 (96523468651399) false = box27658_9_gram113_left := by decide +kernel

private def box27658_9_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram113_run0 0 0 0 7 (96523468651399) true).map Grid.toRows)
private def box27658_9_gram113_right : Option (Grid 12) := box27658_9_gram113_rightRows.map Grid.ofRows
private theorem box27658_9_gram113_right_eq : splitChild? row27658Orientation.signs box27658_9_gram113_run0 0 0 0 7 (96523468651399) true = box27658_9_gram113_right := by decide +kernel

private def box27658_9_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram113_left.bind (run row27658Orientation.signs 32 0xb48282b1b2818471b296b18481939253b6215321987084708270b1709170984097409540b296b284b084b6738273807392539053763261325271427150714071532132702170b7407310))).map Grid.toRows)
private def box27658_9_gram114_run0 : Option (Grid 12) := box27658_9_gram114_run0Rows.map Grid.ofRows
private theorem box27658_9_gram114_run0_eq : (box27658_9_gram113_left.bind (run row27658Orientation.signs 32 0xb48282b1b2818471b296b18481939253b6215321987084708270b1709170984097409540b296b284b084b6738273807392539053763261325271427150714071532132702170b7407310)) = box27658_9_gram114_run0 := by decide +kernel

private def box27658_9_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram114_run0.bind (run row27658Orientation.signs 5 0xb48282b1b2818471b296))).map Grid.toRows)
private def box27658_9_gram114_run32 : Option (Grid 12) := box27658_9_gram114_run32Rows.map Grid.ofRows
private theorem box27658_9_gram114_run32_eq : (box27658_9_gram114_run0.bind (run row27658Orientation.signs 5 0xb48282b1b2818471b296)) = box27658_9_gram114_run32 := by decide +kernel

private theorem box27658_9_gram114_run : box27658_9_gram113_left.bind (run row27658Orientation.signs 37 0xb48282b1b2818471b296b18481939253b6215321987084708270b1709170984097409540b296b284b084b6738273807392539053763261325271427150714071532132702170b7407310) = box27658_9_gram114_run32 :=
  run_from_eq row27658Orientation.signs 32 5 0xb48282b1b2818471b296b18481939253b6215321987084708270b1709170984097409540b296b284b084b6738273807392539053763261325271427150714071532132702170b7407310 box27658_9_gram114_run0_eq (box27658_9_gram114_run32_eq)

def box27658_9_gram114 : Tree 12 := .close 37 0xb48282b1b2818471b296b18481939253b6215321987084708270b1709170984097409540b296b284b084b6738273807392539053763261325271427150714071532132702170b7407310
private theorem box27658_9_gram114_checked : box27658_9_gram114.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram113_left = true :=
  Tree.checkToFrom_close_eq box27658_9_gram114_run (by decide +kernel)

private def box27658_9_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram113_right.bind (run row27658Orientation.signs 32 0x659395636352954065ba90535341b621b5409540b296b284b184b084b193b67382739173817380739253763261324371527142718071507140715321327091702170b74097407310))).map Grid.toRows)
private def box27658_9_gram115_run0 : Option (Grid 12) := box27658_9_gram115_run0Rows.map Grid.ofRows
private theorem box27658_9_gram115_run0_eq : (box27658_9_gram113_right.bind (run row27658Orientation.signs 32 0x659395636352954065ba90535341b621b5409540b296b284b184b084b193b67382739173817380739253763261324371527142718071507140715321327091702170b74097407310)) = box27658_9_gram115_run0 := by decide +kernel

private def box27658_9_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram115_run0.bind (run row27658Orientation.signs 4 0x6593956363529540))).map Grid.toRows)
private def box27658_9_gram115_run32 : Option (Grid 12) := box27658_9_gram115_run32Rows.map Grid.ofRows
private theorem box27658_9_gram115_run32_eq : (box27658_9_gram115_run0.bind (run row27658Orientation.signs 4 0x6593956363529540)) = box27658_9_gram115_run32 := by decide +kernel

private theorem box27658_9_gram115_run : box27658_9_gram113_right.bind (run row27658Orientation.signs 36 0x659395636352954065ba90535341b621b5409540b296b284b184b084b193b67382739173817380739253763261324371527142718071507140715321327091702170b74097407310) = box27658_9_gram115_run32 :=
  run_from_eq row27658Orientation.signs 32 4 0x659395636352954065ba90535341b621b5409540b296b284b184b084b193b67382739173817380739253763261324371527142718071507140715321327091702170b74097407310 box27658_9_gram115_run0_eq (box27658_9_gram115_run32_eq)

def box27658_9_gram115 : Tree 12 := .close 36 0x659395636352954065ba90535341b621b5409540b296b284b184b084b193b67382739173817380739253763261324371527142718071507140715321327091702170b74097407310
private theorem box27658_9_gram115_checked : box27658_9_gram115.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram113_right = true :=
  Tree.checkToFrom_close_eq box27658_9_gram115_run (by decide +kernel)

def box27658_9_gram113 : Tree 12 := .split 20 0x954090539540b3849053b281534143509540b0848073847154718271527180715071407121707310 0 7 (96523468651399) box27658_9_gram114 box27658_9_gram115
private theorem box27658_9_gram113_checked : box27658_9_gram113.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram112_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram113_run box27658_9_gram113_left_eq box27658_9_gram113_right_eq box27658_9_gram114_checked box27658_9_gram115_checked

private def box27658_9_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram112_right.bind (run row27658Orientation.signs 32 0xb281827121b8b296b1a59265a16582b481639253a1b2b18295626352b1526152b281847182718621b52165bab587b187b296a265926582b4b28481639253b1526152857184718271b721862165bab187b296926581636152b7218621b54065ba86b9b187b296926582b4b0926152b721b621987098409740954065bab2969265925390536132b6219540612065bab2969265925390536053b6219540612065bab296905360536152b621954065bab2966152b62165ba6197b296917492539053b621974095406197b296b284b184917492539053b6908270b170b7409740b540954053106094b0848073607361527632b2818471547182715271427150714071327021707310))).map Grid.toRows)
private def box27658_9_gram116_run0 : Option (Grid 12) := box27658_9_gram116_run0Rows.map Grid.ofRows
private theorem box27658_9_gram116_run0_eq : (box27658_9_gram112_right.bind (run row27658Orientation.signs 32 0xb281827121b8b296b1a59265a16582b481639253a1b2b18295626352b1526152b281847182718621b52165bab587b187b296a265926582b4b28481639253b1526152857184718271b721862165bab187b296926581636152b7218621b54065ba86b9b187b296926582b4b0926152b721b621987098409740954065bab2969265925390536132b6219540612065bab2969265925390536053b6219540612065bab296905360536152b621954065bab2966152b62165ba6197b296917492539053b621974095406197b296b284b184917492539053b6908270b170b7409740b540954053106094b0848073607361527632b2818471547182715271427150714071327021707310)) = box27658_9_gram116_run0 := by decide +kernel

private def box27658_9_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram116_run0.bind (run row27658Orientation.signs 32 0xb281827121b8b296b1a59265a16582b481639253a1b2b18295626352b1526152b281847182718621b52165bab587b187b296a265926582b4b28481639253b1526152857184718271b721862165bab187b296926581636152b7218621b54065ba86b9b187b296926582b4b0926152b721b621987098409740954065bab2969265925390536132b6219540612065bab2969265925390536053b6219540612065bab296905360536152b621954065bab2966152b62165ba6197b296917492539053b62197409540))).map Grid.toRows)
private def box27658_9_gram116_run32 : Option (Grid 12) := box27658_9_gram116_run32Rows.map Grid.ofRows
private theorem box27658_9_gram116_run32_eq : (box27658_9_gram116_run0.bind (run row27658Orientation.signs 32 0xb281827121b8b296b1a59265a16582b481639253a1b2b18295626352b1526152b281847182718621b52165bab587b187b296a265926582b4b28481639253b1526152857184718271b721862165bab187b296926581636152b7218621b54065ba86b9b187b296926582b4b0926152b721b621987098409740954065bab2969265925390536132b6219540612065bab2969265925390536053b6219540612065bab296905360536152b621954065bab2966152b62165ba6197b296917492539053b62197409540)) = box27658_9_gram116_run32 := by decide +kernel

private def box27658_9_gram116_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram116_run32.bind (run row27658Orientation.signs 32 0xb281827121b8b296b1a59265a16582b481639253a1b2b18295626352b1526152b281847182718621b52165bab587b187b296a265926582b4b28481639253b1526152857184718271b721862165bab187b296926581636152b7218621b54065ba86b9b187b296926582b4b0926152b721b621987098409740954065bab2969265925390536132))).map Grid.toRows)
private def box27658_9_gram116_run64 : Option (Grid 12) := box27658_9_gram116_run64Rows.map Grid.ofRows
private theorem box27658_9_gram116_run64_eq : (box27658_9_gram116_run32.bind (run row27658Orientation.signs 32 0xb281827121b8b296b1a59265a16582b481639253a1b2b18295626352b1526152b281847182718621b52165bab587b187b296a265926582b4b28481639253b1526152857184718271b721862165bab187b296926581636152b7218621b54065ba86b9b187b296926582b4b0926152b721b621987098409740954065bab2969265925390536132)) = box27658_9_gram116_run64 := by decide +kernel

private def box27658_9_gram116_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram116_run64.bind (run row27658Orientation.signs 32 0xb281827121b8b296b1a59265a16582b481639253a1b2b18295626352b1526152b281847182718621b52165bab587b187b296a265926582b4b28481639253b152615285718471))).map Grid.toRows)
private def box27658_9_gram116_run96 : Option (Grid 12) := box27658_9_gram116_run96Rows.map Grid.ofRows
private theorem box27658_9_gram116_run96_eq : (box27658_9_gram116_run64.bind (run row27658Orientation.signs 32 0xb281827121b8b296b1a59265a16582b481639253a1b2b18295626352b1526152b281847182718621b52165bab587b187b296a265926582b4b28481639253b152615285718471)) = box27658_9_gram116_run96 := by decide +kernel

private def box27658_9_gram116_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram116_run96.bind (run row27658Orientation.signs 3 0xb281827121b8))).map Grid.toRows)
private def box27658_9_gram116_run128 : Option (Grid 12) := box27658_9_gram116_run128Rows.map Grid.ofRows
private theorem box27658_9_gram116_run128_eq : (box27658_9_gram116_run96.bind (run row27658Orientation.signs 3 0xb281827121b8)) = box27658_9_gram116_run128 := by decide +kernel

private theorem box27658_9_gram116_run : box27658_9_gram112_right.bind (run row27658Orientation.signs 131 0xb281827121b8b296b1a59265a16582b481639253a1b2b18295626352b1526152b281847182718621b52165bab587b187b296a265926582b4b28481639253b1526152857184718271b721862165bab187b296926581636152b7218621b54065ba86b9b187b296926582b4b0926152b721b621987098409740954065bab2969265925390536132b6219540612065bab2969265925390536053b6219540612065bab296905360536152b621954065bab2966152b62165ba6197b296917492539053b621974095406197b296b284b184917492539053b6908270b170b7409740b540954053106094b0848073607361527632b2818471547182715271427150714071327021707310) = box27658_9_gram116_run128 :=
  run_from_eq row27658Orientation.signs 32 99 0xb281827121b8b296b1a59265a16582b481639253a1b2b18295626352b1526152b281847182718621b52165bab587b187b296a265926582b4b28481639253b1526152857184718271b721862165bab187b296926581636152b7218621b54065ba86b9b187b296926582b4b0926152b721b621987098409740954065bab2969265925390536132b6219540612065bab2969265925390536053b6219540612065bab296905360536152b621954065bab2966152b62165ba6197b296917492539053b621974095406197b296b284b184917492539053b6908270b170b7409740b540954053106094b0848073607361527632b2818471547182715271427150714071327021707310 box27658_9_gram116_run0_eq (run_from_eq row27658Orientation.signs 32 67 0xb281827121b8b296b1a59265a16582b481639253a1b2b18295626352b1526152b281847182718621b52165bab587b187b296a265926582b4b28481639253b1526152857184718271b721862165bab187b296926581636152b7218621b54065ba86b9b187b296926582b4b0926152b721b621987098409740954065bab2969265925390536132b6219540612065bab2969265925390536053b6219540612065bab296905360536152b621954065bab2966152b62165ba6197b296917492539053b62197409540 box27658_9_gram116_run32_eq (run_from_eq row27658Orientation.signs 32 35 0xb281827121b8b296b1a59265a16582b481639253a1b2b18295626352b1526152b281847182718621b52165bab587b187b296a265926582b4b28481639253b1526152857184718271b721862165bab187b296926581636152b7218621b54065ba86b9b187b296926582b4b0926152b721b621987098409740954065bab2969265925390536132 box27658_9_gram116_run64_eq (run_from_eq row27658Orientation.signs 32 3 0xb281827121b8b296b1a59265a16582b481639253a1b2b18295626352b1526152b281847182718621b52165bab587b187b296a265926582b4b28481639253b152615285718471 box27658_9_gram116_run96_eq (box27658_9_gram116_run128_eq))))

def box27658_9_gram116 : Tree 12 := .close 131 0xb281827121b8b296b1a59265a16582b481639253a1b2b18295626352b1526152b281847182718621b52165bab587b187b296a265926582b4b28481639253b1526152857184718271b721862165bab187b296926581636152b7218621b54065ba86b9b187b296926582b4b0926152b721b621987098409740954065bab2969265925390536132b6219540612065bab2969265925390536053b6219540612065bab296905360536152b621954065bab2966152b62165ba6197b296917492539053b621974095406197b296b284b184917492539053b6908270b170b7409740b540954053106094b0848073607361527632b2818471547182715271427150714071327021707310
private theorem box27658_9_gram116_checked : box27658_9_gram116.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram112_right = true :=
  Tree.checkToFrom_close_eq box27658_9_gram116_run (by decide +kernel)

def box27658_9_gram112 : Tree 12 := .split 18 0xb193b384b29092704350974091402130b0845074b0838073765342534371407132707310 1 7 (-86261435337567) box27658_9_gram113 box27658_9_gram116
private theorem box27658_9_gram112_checked : box27658_9_gram112.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram111_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram112_run box27658_9_gram112_left_eq box27658_9_gram112_right_eq box27658_9_gram113_checked box27658_9_gram116_checked

private def box27658_9_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram111_right.bind (run row27658Orientation.signs 4 0xb083b38443508071))).map Grid.toRows)
private def box27658_9_gram117_run0 : Option (Grid 12) := box27658_9_gram117_run0Rows.map Grid.ofRows
private theorem box27658_9_gram117_run0_eq : (box27658_9_gram111_right.bind (run row27658Orientation.signs 4 0xb083b38443508071)) = box27658_9_gram117_run0 := by decide +kernel

private theorem box27658_9_gram117_run : box27658_9_gram111_right.bind (run row27658Orientation.signs 4 0xb083b38443508071) = box27658_9_gram117_run0 :=
  box27658_9_gram117_run0_eq

private def box27658_9_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram117_run0 0 0 1 7 (-86261435337567) false).map Grid.toRows)
private def box27658_9_gram117_left : Option (Grid 12) := box27658_9_gram117_leftRows.map Grid.ofRows
private theorem box27658_9_gram117_left_eq : splitChild? row27658Orientation.signs box27658_9_gram117_run0 0 0 1 7 (-86261435337567) false = box27658_9_gram117_left := by decide +kernel

private def box27658_9_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram117_run0 0 0 1 7 (-86261435337567) true).map Grid.toRows)
private def box27658_9_gram117_right : Option (Grid 12) := box27658_9_gram117_rightRows.map Grid.ofRows
private theorem box27658_9_gram117_right_eq : splitChild? row27658Orientation.signs box27658_9_gram117_run0 0 0 1 7 (-86261435337567) true = box27658_9_gram117_right := by decide +kernel

private def box27658_9_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram117_left.bind (run row27658Orientation.signs 16 0xb184b1939174974090539540425353414031b384847154714371507132707310))).map Grid.toRows)
private def box27658_9_gram118_run0 : Option (Grid 12) := box27658_9_gram118_run0Rows.map Grid.ofRows
private theorem box27658_9_gram118_run0_eq : (box27658_9_gram117_left.bind (run row27658Orientation.signs 16 0xb184b1939174974090539540425353414031b384847154714371507132707310)) = box27658_9_gram118_run0 := by decide +kernel

private theorem box27658_9_gram118_run : box27658_9_gram117_left.bind (run row27658Orientation.signs 16 0xb184b1939174974090539540425353414031b384847154714371507132707310) = box27658_9_gram118_run0 :=
  box27658_9_gram118_run0_eq

private def box27658_9_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram118_run0 0 0 0 7 (107785939695935) false).map Grid.toRows)
private def box27658_9_gram118_left : Option (Grid 12) := box27658_9_gram118_leftRows.map Grid.ofRows
private theorem box27658_9_gram118_left_eq : splitChild? row27658Orientation.signs box27658_9_gram118_run0 0 0 0 7 (107785939695935) false = box27658_9_gram118_left := by decide +kernel

private def box27658_9_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram118_run0 0 0 0 7 (107785939695935) true).map Grid.toRows)
private def box27658_9_gram118_right : Option (Grid 12) := box27658_9_gram118_rightRows.map Grid.ofRows
private theorem box27658_9_gram118_right_eq : splitChild? row27658Orientation.signs box27658_9_gram118_run0 0 0 0 7 (107785939695935) true = box27658_9_gram118_right := by decide +kernel

private def box27658_9_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram118_left.bind (run row27658Orientation.signs 32 0xb296b6a5b69565bab69565bab695b5939270954065ba6197b6959174b593925390539740954065bab6959053954065bab695b593905395409053954090539540b284905365326132b2818271527142715341b2909270217095402130b384b084507476324371407132707310))).map Grid.toRows)
private def box27658_9_gram119_run0 : Option (Grid 12) := box27658_9_gram119_run0Rows.map Grid.ofRows
private theorem box27658_9_gram119_run0_eq : (box27658_9_gram118_left.bind (run row27658Orientation.signs 32 0xb296b6a5b69565bab69565bab695b5939270954065ba6197b6959174b593925390539740954065bab6959053954065bab695b593905395409053954090539540b284905365326132b2818271527142715341b2909270217095402130b384b084507476324371407132707310)) = box27658_9_gram119_run0 := by decide +kernel

private def box27658_9_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram119_run0.bind (run row27658Orientation.signs 22 0xb296b6a5b69565bab69565bab695b5939270954065ba6197b6959174b593925390539740954065bab6959053))).map Grid.toRows)
private def box27658_9_gram119_run32 : Option (Grid 12) := box27658_9_gram119_run32Rows.map Grid.ofRows
private theorem box27658_9_gram119_run32_eq : (box27658_9_gram119_run0.bind (run row27658Orientation.signs 22 0xb296b6a5b69565bab69565bab695b5939270954065ba6197b6959174b593925390539740954065bab6959053)) = box27658_9_gram119_run32 := by decide +kernel

private theorem box27658_9_gram119_run : box27658_9_gram118_left.bind (run row27658Orientation.signs 54 0xb296b6a5b69565bab69565bab695b5939270954065ba6197b6959174b593925390539740954065bab6959053954065bab695b593905395409053954090539540b284905365326132b2818271527142715341b2909270217095402130b384b084507476324371407132707310) = box27658_9_gram119_run32 :=
  run_from_eq row27658Orientation.signs 32 22 0xb296b6a5b69565bab69565bab695b5939270954065ba6197b6959174b593925390539740954065bab6959053954065bab695b593905395409053954090539540b284905365326132b2818271527142715341b2909270217095402130b384b084507476324371407132707310 box27658_9_gram119_run0_eq (box27658_9_gram119_run32_eq)

private def box27658_9_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram119_run32 0 0 1 7 (-89122527541006) false).map Grid.toRows)
private def box27658_9_gram119_left : Option (Grid 12) := box27658_9_gram119_leftRows.map Grid.ofRows
private theorem box27658_9_gram119_left_eq : splitChild? row27658Orientation.signs box27658_9_gram119_run32 0 0 1 7 (-89122527541006) false = box27658_9_gram119_left := by decide +kernel

private def box27658_9_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram119_run32 0 0 1 7 (-89122527541006) true).map Grid.toRows)
private def box27658_9_gram119_right : Option (Grid 12) := box27658_9_gram119_rightRows.map Grid.ofRows
private theorem box27658_9_gram119_right_eq : splitChild? row27658Orientation.signs box27658_9_gram119_run32 0 0 1 7 (-89122527541006) true = box27658_9_gram119_right := by decide +kernel

private def box27658_9_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram119_left.bind (run row27658Orientation.signs 29 0x21b8b176b6a5b2a5a265b59361526532b7815341b740954065bab384b184b084807390537632847154714371827152715071b621327021707310))).map Grid.toRows)
private def box27658_9_gram120_run0 : Option (Grid 12) := box27658_9_gram120_run0Rows.map Grid.ofRows
private theorem box27658_9_gram120_run0_eq : (box27658_9_gram119_left.bind (run row27658Orientation.signs 29 0x21b8b176b6a5b2a5a265b59361526532b7815341b740954065bab384b184b084807390537632847154714371827152715071b621327021707310)) = box27658_9_gram120_run0 := by decide +kernel

private theorem box27658_9_gram120_run : box27658_9_gram119_left.bind (run row27658Orientation.signs 29 0x21b8b176b6a5b2a5a265b59361526532b7815341b740954065bab384b184b084807390537632847154714371827152715071b621327021707310) = box27658_9_gram120_run0 :=
  box27658_9_gram120_run0_eq

def box27658_9_gram120 : Tree 12 := .close 29 0x21b8b176b6a5b2a5a265b59361526532b7815341b740954065bab384b184b084807390537632847154714371827152715071b621327021707310
private theorem box27658_9_gram120_checked : box27658_9_gram120.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram119_left = true :=
  Tree.checkToFrom_close_eq box27658_9_gram120_run (by decide +kernel)

private def box27658_9_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram119_right.bind (run row27658Orientation.signs 28 0x21b6b6a5b284b184b59361526532847182715341b621954065bab384b284b18482738173547143715271427150714071b621327021707310))).map Grid.toRows)
private def box27658_9_gram121_run0 : Option (Grid 12) := box27658_9_gram121_run0Rows.map Grid.ofRows
private theorem box27658_9_gram121_run0_eq : (box27658_9_gram119_right.bind (run row27658Orientation.signs 28 0x21b6b6a5b284b184b59361526532847182715341b621954065bab384b284b18482738173547143715271427150714071b621327021707310)) = box27658_9_gram121_run0 := by decide +kernel

private theorem box27658_9_gram121_run : box27658_9_gram119_right.bind (run row27658Orientation.signs 28 0x21b6b6a5b284b184b59361526532847182715341b621954065bab384b284b18482738173547143715271427150714071b621327021707310) = box27658_9_gram121_run0 :=
  box27658_9_gram121_run0_eq

def box27658_9_gram121 : Tree 12 := .close 28 0x21b6b6a5b284b184b59361526532847182715341b621954065bab384b284b18482738173547143715271427150714071b621327021707310
private theorem box27658_9_gram121_checked : box27658_9_gram121.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram119_right = true :=
  Tree.checkToFrom_close_eq box27658_9_gram121_run (by decide +kernel)

def box27658_9_gram119 : Tree 12 := .split 54 0xb296b6a5b69565bab69565bab695b5939270954065ba6197b6959174b593925390539740954065bab6959053954065bab695b593905395409053954090539540b284905365326132b2818271527142715341b2909270217095402130b384b084507476324371407132707310 1 7 (-89122527541006) box27658_9_gram120 box27658_9_gram121
private theorem box27658_9_gram119_checked : box27658_9_gram119.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram118_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram119_run box27658_9_gram119_left_eq box27658_9_gram119_right_eq box27658_9_gram120_checked box27658_9_gram121_checked

private def box27658_9_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram118_right.bind (run row27658Orientation.signs 31 0x65bab695b5939740954065bab695b593905365325031b2909270427095409140b083527390535341504140319540b3849053867276324371507132707310))).map Grid.toRows)
private def box27658_9_gram122_run0 : Option (Grid 12) := box27658_9_gram122_run0Rows.map Grid.ofRows
private theorem box27658_9_gram122_run0_eq : (box27658_9_gram118_right.bind (run row27658Orientation.signs 31 0x65bab695b5939740954065bab695b593905365325031b2909270427095409140b083527390535341504140319540b3849053867276324371507132707310)) = box27658_9_gram122_run0 := by decide +kernel

private theorem box27658_9_gram122_run : box27658_9_gram118_right.bind (run row27658Orientation.signs 31 0x65bab695b5939740954065bab695b593905365325031b2909270427095409140b083527390535341504140319540b3849053867276324371507132707310) = box27658_9_gram122_run0 :=
  box27658_9_gram122_run0_eq

private def box27658_9_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram122_run0 0 0 1 7 (-89122527541006) false).map Grid.toRows)
private def box27658_9_gram122_left : Option (Grid 12) := box27658_9_gram122_leftRows.map Grid.ofRows
private theorem box27658_9_gram122_left_eq : splitChild? row27658Orientation.signs box27658_9_gram122_run0 0 0 1 7 (-89122527541006) false = box27658_9_gram122_left := by decide +kernel

private def box27658_9_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram122_run0 0 0 1 7 (-89122527541006) true).map Grid.toRows)
private def box27658_9_gram122_right : Option (Grid 12) := box27658_9_gram122_rightRows.map Grid.ofRows
private theorem box27658_9_gram122_right_eq : splitChild? row27658Orientation.signs box27658_9_gram122_run0 0 0 1 7 (-89122527541006) true = box27658_9_gram122_right := by decide +kernel

private def box27658_9_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram122_left.bind (run row27658Orientation.signs 32 0xb587b5a6b7a5b6a5b593b683a763b352a3526532b28186715341a321b7908270954065ba86b9a3b961b9a397a9b6b6a5b2a5b695a265a165b38491742174b19365735273917361739853a1527632857154714371827150714071327021707310))).map Grid.toRows)
private def box27658_9_gram123_run0 : Option (Grid 12) := box27658_9_gram123_run0Rows.map Grid.ofRows
private theorem box27658_9_gram123_run0_eq : (box27658_9_gram122_left.bind (run row27658Orientation.signs 32 0xb587b5a6b7a5b6a5b593b683a763b352a3526532b28186715341a321b7908270954065ba86b9a3b961b9a397a9b6b6a5b2a5b695a265a165b38491742174b19365735273917361739853a1527632857154714371827150714071327021707310)) = box27658_9_gram123_run0 := by decide +kernel

private def box27658_9_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram123_run0.bind (run row27658Orientation.signs 16 0xb587b5a6b7a5b6a5b593b683a763b352a3526532b28186715341a321b7908270))).map Grid.toRows)
private def box27658_9_gram123_run32 : Option (Grid 12) := box27658_9_gram123_run32Rows.map Grid.ofRows
private theorem box27658_9_gram123_run32_eq : (box27658_9_gram123_run0.bind (run row27658Orientation.signs 16 0xb587b5a6b7a5b6a5b593b683a763b352a3526532b28186715341a321b7908270)) = box27658_9_gram123_run32 := by decide +kernel

private theorem box27658_9_gram123_run : box27658_9_gram122_left.bind (run row27658Orientation.signs 48 0xb587b5a6b7a5b6a5b593b683a763b352a3526532b28186715341a321b7908270954065ba86b9a3b961b9a397a9b6b6a5b2a5b695a265a165b38491742174b19365735273917361739853a1527632857154714371827150714071327021707310) = box27658_9_gram123_run32 :=
  run_from_eq row27658Orientation.signs 32 16 0xb587b5a6b7a5b6a5b593b683a763b352a3526532b28186715341a321b7908270954065ba86b9a3b961b9a397a9b6b6a5b2a5b695a265a165b38491742174b19365735273917361739853a1527632857154714371827150714071327021707310 box27658_9_gram123_run0_eq (box27658_9_gram123_run32_eq)

def box27658_9_gram123 : Tree 12 := .close 48 0xb587b5a6b7a5b6a5b593b683a763b352a3526532b28186715341a321b7908270954065ba86b9a3b961b9a397a9b6b6a5b2a5b695a265a165b38491742174b19365735273917361739853a1527632857154714371827150714071327021707310
private theorem box27658_9_gram123_checked : box27658_9_gram123.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram122_left = true :=
  Tree.checkToFrom_close_eq box27658_9_gram123_run (by decide +kernel)

private def box27658_9_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram122_right.bind (run row27658Orientation.signs 32 0xb6a5b695b59365939563b3526352954065bab296b6a5b695b593527392539053653253415041403192709740954065bab695b384527390536532547143715071407132707310))).map Grid.toRows)
private def box27658_9_gram124_run0 : Option (Grid 12) := box27658_9_gram124_run0Rows.map Grid.ofRows
private theorem box27658_9_gram124_run0_eq : (box27658_9_gram122_right.bind (run row27658Orientation.signs 32 0xb6a5b695b59365939563b3526352954065bab296b6a5b695b593527392539053653253415041403192709740954065bab695b384527390536532547143715071407132707310)) = box27658_9_gram124_run0 := by decide +kernel

private def box27658_9_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram124_run0.bind (run row27658Orientation.signs 3 0xb6a5b695b593))).map Grid.toRows)
private def box27658_9_gram124_run32 : Option (Grid 12) := box27658_9_gram124_run32Rows.map Grid.ofRows
private theorem box27658_9_gram124_run32_eq : (box27658_9_gram124_run0.bind (run row27658Orientation.signs 3 0xb6a5b695b593)) = box27658_9_gram124_run32 := by decide +kernel

private theorem box27658_9_gram124_run : box27658_9_gram122_right.bind (run row27658Orientation.signs 35 0xb6a5b695b59365939563b3526352954065bab296b6a5b695b593527392539053653253415041403192709740954065bab695b384527390536532547143715071407132707310) = box27658_9_gram124_run32 :=
  run_from_eq row27658Orientation.signs 32 3 0xb6a5b695b59365939563b3526352954065bab296b6a5b695b593527392539053653253415041403192709740954065bab695b384527390536532547143715071407132707310 box27658_9_gram124_run0_eq (box27658_9_gram124_run32_eq)

def box27658_9_gram124 : Tree 12 := .close 35 0xb6a5b695b59365939563b3526352954065bab296b6a5b695b593527392539053653253415041403192709740954065bab695b384527390536532547143715071407132707310
private theorem box27658_9_gram124_checked : box27658_9_gram124.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram122_right = true :=
  Tree.checkToFrom_close_eq box27658_9_gram124_run (by decide +kernel)

def box27658_9_gram122 : Tree 12 := .split 31 0x65bab695b5939740954065bab695b593905365325031b2909270427095409140b083527390535341504140319540b3849053867276324371507132707310 1 7 (-89122527541006) box27658_9_gram123 box27658_9_gram124
private theorem box27658_9_gram122_checked : box27658_9_gram122.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram118_right = true :=
  Tree.checkToFrom_split_eq box27658_9_gram122_run box27658_9_gram122_left_eq box27658_9_gram122_right_eq box27658_9_gram123_checked box27658_9_gram124_checked

def box27658_9_gram118 : Tree 12 := .split 16 0xb184b1939174974090539540425353414031b384847154714371507132707310 0 7 (107785939695935) box27658_9_gram119 box27658_9_gram122
private theorem box27658_9_gram118_checked : box27658_9_gram118.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram117_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram118_run box27658_9_gram118_left_eq box27658_9_gram118_right_eq box27658_9_gram119_checked box27658_9_gram122_checked

private def box27658_9_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram117_right.bind (run row27658Orientation.signs 25 0x9174b19390539740954021749053427095409140b0845074425390534071534140319540b384847154714371507132707310))).map Grid.toRows)
private def box27658_9_gram125_run0 : Option (Grid 12) := box27658_9_gram125_run0Rows.map Grid.ofRows
private theorem box27658_9_gram125_run0_eq : (box27658_9_gram117_right.bind (run row27658Orientation.signs 25 0x9174b19390539740954021749053427095409140b0845074425390534071534140319540b384847154714371507132707310)) = box27658_9_gram125_run0 := by decide +kernel

private theorem box27658_9_gram125_run : box27658_9_gram117_right.bind (run row27658Orientation.signs 25 0x9174b19390539740954021749053427095409140b0845074425390534071534140319540b384847154714371507132707310) = box27658_9_gram125_run0 :=
  box27658_9_gram125_run0_eq

private def box27658_9_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram125_run0 0 0 0 7 (107785939695935) false).map Grid.toRows)
private def box27658_9_gram125_left : Option (Grid 12) := box27658_9_gram125_leftRows.map Grid.ofRows
private theorem box27658_9_gram125_left_eq : splitChild? row27658Orientation.signs box27658_9_gram125_run0 0 0 0 7 (107785939695935) false = box27658_9_gram125_left := by decide +kernel

private def box27658_9_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram125_run0 0 0 0 7 (107785939695935) true).map Grid.toRows)
private def box27658_9_gram125_right : Option (Grid 12) := box27658_9_gram125_rightRows.map Grid.ofRows
private theorem box27658_9_gram125_right_eq : splitChild? row27658Orientation.signs box27658_9_gram125_run0 0 0 0 7 (107785939695935) true = box27658_9_gram125_right := by decide +kernel

private def box27658_9_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram125_left.bind (run row27658Orientation.signs 32 0xb296b6a59265b284b59392538471b621b321954065bab296b284b1849253905365328132847150715341b6218270b540b296b284b184b0845074b1938173807392536132b28143718271527142714071b290927032709170217097407310))).map Grid.toRows)
private def box27658_9_gram126_run0 : Option (Grid 12) := box27658_9_gram126_run0Rows.map Grid.ofRows
private theorem box27658_9_gram126_run0_eq : (box27658_9_gram125_left.bind (run row27658Orientation.signs 32 0xb296b6a59265b284b59392538471b621b321954065bab296b284b1849253905365328132847150715341b6218270b540b296b284b184b0845074b1938173807392536132b28143718271527142714071b290927032709170217097407310)) = box27658_9_gram126_run0 := by decide +kernel

private def box27658_9_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram126_run0.bind (run row27658Orientation.signs 15 0xb296b6a59265b284b59392538471b621b321954065bab296b284b1849253))).map Grid.toRows)
private def box27658_9_gram126_run32 : Option (Grid 12) := box27658_9_gram126_run32Rows.map Grid.ofRows
private theorem box27658_9_gram126_run32_eq : (box27658_9_gram126_run0.bind (run row27658Orientation.signs 15 0xb296b6a59265b284b59392538471b621b321954065bab296b284b1849253)) = box27658_9_gram126_run32 := by decide +kernel

private theorem box27658_9_gram126_run : box27658_9_gram125_left.bind (run row27658Orientation.signs 47 0xb296b6a59265b284b59392538471b621b321954065bab296b284b1849253905365328132847150715341b6218270b540b296b284b184b0845074b1938173807392536132b28143718271527142714071b290927032709170217097407310) = box27658_9_gram126_run32 :=
  run_from_eq row27658Orientation.signs 32 15 0xb296b6a59265b284b59392538471b621b321954065bab296b284b1849253905365328132847150715341b6218270b540b296b284b184b0845074b1938173807392536132b28143718271527142714071b290927032709170217097407310 box27658_9_gram126_run0_eq (box27658_9_gram126_run32_eq)

def box27658_9_gram126 : Tree 12 := .close 47 0xb296b6a59265b284b59392538471b621b321954065bab296b284b1849253905365328132847150715341b6218270b540b296b284b184b0845074b1938173807392536132b28143718271527142714071b290927032709170217097407310
private theorem box27658_9_gram126_checked : box27658_9_gram126.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram125_left = true :=
  Tree.checkToFrom_close_eq box27658_9_gram126_run (by decide +kernel)

private def box27658_9_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram125_right.bind (run row27658Orientation.signs 32 0x81b2b1626152b132b28165bab296b6a59265b593b1a2a152b621b32165bab296b6a5a2656152b621954065ba6197b2969174b59392539053b6219270974095406197b2969174b67392539053b781927097409540b284b184b193905365326132b2818271527142715341b290927042702170b74095402130b384b084507480739053763243715071407132707310))).map Grid.toRows)
private def box27658_9_gram127_run0 : Option (Grid 12) := box27658_9_gram127_run0Rows.map Grid.ofRows
private theorem box27658_9_gram127_run0_eq : (box27658_9_gram125_right.bind (run row27658Orientation.signs 32 0x81b2b1626152b132b28165bab296b6a59265b593b1a2a152b621b32165bab296b6a5a2656152b621954065ba6197b2969174b59392539053b6219270974095406197b2969174b67392539053b781927097409540b284b184b193905365326132b2818271527142715341b290927042702170b74095402130b384b084507480739053763243715071407132707310)) = box27658_9_gram127_run0 := by decide +kernel

private def box27658_9_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram127_run0.bind (run row27658Orientation.signs 32 0x81b2b1626152b132b28165bab296b6a59265b593b1a2a152b621b32165bab296b6a5a2656152b621954065ba6197b2969174b59392539053b6219270974095406197b2969174b67392539053b781))).map Grid.toRows)
private def box27658_9_gram127_run32 : Option (Grid 12) := box27658_9_gram127_run32Rows.map Grid.ofRows
private theorem box27658_9_gram127_run32_eq : (box27658_9_gram127_run0.bind (run row27658Orientation.signs 32 0x81b2b1626152b132b28165bab296b6a59265b593b1a2a152b621b32165bab296b6a5a2656152b621954065ba6197b2969174b59392539053b6219270974095406197b2969174b67392539053b781)) = box27658_9_gram127_run32 := by decide +kernel

private def box27658_9_gram127_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram127_run32.bind (run row27658Orientation.signs 7 0x81b2b1626152b132b28165bab296))).map Grid.toRows)
private def box27658_9_gram127_run64 : Option (Grid 12) := box27658_9_gram127_run64Rows.map Grid.ofRows
private theorem box27658_9_gram127_run64_eq : (box27658_9_gram127_run32.bind (run row27658Orientation.signs 7 0x81b2b1626152b132b28165bab296)) = box27658_9_gram127_run64 := by decide +kernel

private theorem box27658_9_gram127_run : box27658_9_gram125_right.bind (run row27658Orientation.signs 71 0x81b2b1626152b132b28165bab296b6a59265b593b1a2a152b621b32165bab296b6a5a2656152b621954065ba6197b2969174b59392539053b6219270974095406197b2969174b67392539053b781927097409540b284b184b193905365326132b2818271527142715341b290927042702170b74095402130b384b084507480739053763243715071407132707310) = box27658_9_gram127_run64 :=
  run_from_eq row27658Orientation.signs 32 39 0x81b2b1626152b132b28165bab296b6a59265b593b1a2a152b621b32165bab296b6a5a2656152b621954065ba6197b2969174b59392539053b6219270974095406197b2969174b67392539053b781927097409540b284b184b193905365326132b2818271527142715341b290927042702170b74095402130b384b084507480739053763243715071407132707310 box27658_9_gram127_run0_eq (run_from_eq row27658Orientation.signs 32 7 0x81b2b1626152b132b28165bab296b6a59265b593b1a2a152b621b32165bab296b6a5a2656152b621954065ba6197b2969174b59392539053b6219270974095406197b2969174b67392539053b781 box27658_9_gram127_run32_eq (box27658_9_gram127_run64_eq))

def box27658_9_gram127 : Tree 12 := .close 71 0x81b2b1626152b132b28165bab296b6a59265b593b1a2a152b621b32165bab296b6a5a2656152b621954065ba6197b2969174b59392539053b6219270974095406197b2969174b67392539053b781927097409540b284b184b193905365326132b2818271527142715341b290927042702170b74095402130b384b084507480739053763243715071407132707310
private theorem box27658_9_gram127_checked : box27658_9_gram127.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram125_right = true :=
  Tree.checkToFrom_close_eq box27658_9_gram127_run (by decide +kernel)

def box27658_9_gram125 : Tree 12 := .split 25 0x9174b19390539740954021749053427095409140b0845074425390534071534140319540b384847154714371507132707310 0 7 (107785939695935) box27658_9_gram126 box27658_9_gram127
private theorem box27658_9_gram125_checked : box27658_9_gram125.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram117_right = true :=
  Tree.checkToFrom_split_eq box27658_9_gram125_run box27658_9_gram125_left_eq box27658_9_gram125_right_eq box27658_9_gram126_checked box27658_9_gram127_checked

def box27658_9_gram117 : Tree 12 := .split 4 0xb083b38443508071 1 7 (-86261435337567) box27658_9_gram118 box27658_9_gram125
private theorem box27658_9_gram117_checked : box27658_9_gram117.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram111_right = true :=
  Tree.checkToFrom_split_eq box27658_9_gram117_run box27658_9_gram117_left_eq box27658_9_gram117_right_eq box27658_9_gram118_checked box27658_9_gram125_checked

def box27658_9_gram111 : Tree 12 := .split 6 0xb38497539540547180715071 0 7 (102154704173667) box27658_9_gram112 box27658_9_gram117
theorem box27658_9_gram111_checked : box27658_9_gram111.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram110_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram111_run box27658_9_gram111_left_eq box27658_9_gram111_right_eq box27658_9_gram112_checked box27658_9_gram117_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
