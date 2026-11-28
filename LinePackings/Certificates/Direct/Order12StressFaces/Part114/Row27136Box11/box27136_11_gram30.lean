module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box11.Bounds

/-! # Gram checks for row 27136 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27136_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram29_left.bind (run row27136Orientation.signs 4 0x9043649771949374))).map Grid.toRows)
private def box27136_11_gram30_run0 : Option (Grid 12) := box27136_11_gram30_run0Rows.map Grid.ofRows
private theorem box27136_11_gram30_run0_eq : (box27136_11_gram29_left.bind (run row27136Orientation.signs 4 0x9043649771949374)) = box27136_11_gram30_run0 := by decide +kernel

private theorem box27136_11_gram30_run : box27136_11_gram29_left.bind (run row27136Orientation.signs 4 0x9043649771949374) = box27136_11_gram30_run0 :=
  box27136_11_gram30_run0_eq

private def box27136_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram30_run0 0 0 3 7 (141247229609602) false).map Grid.toRows)
private def box27136_11_gram30_left : Option (Grid 12) := box27136_11_gram30_leftRows.map Grid.ofRows
private theorem box27136_11_gram30_left_eq : splitChild? row27136Orientation.signs box27136_11_gram30_run0 0 0 3 7 (141247229609602) false = box27136_11_gram30_left := by decide +kernel

private def box27136_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram30_run0 0 0 3 7 (141247229609602) true).map Grid.toRows)
private def box27136_11_gram30_right : Option (Grid 12) := box27136_11_gram30_rightRows.map Grid.ofRows
private theorem box27136_11_gram30_right_eq : splitChild? row27136Orientation.signs box27136_11_gram30_run0 0 0 3 7 (141247229609602) true = box27136_11_gram30_right := by decide +kernel

private theorem box27136_11_gram31_run : box27136_11_gram30_left.bind (run row27136Orientation.signs 0 0x0) = box27136_11_gram30_left :=
  run_from_zero row27136Orientation.signs 0 box27136_11_gram30_left

private def box27136_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram30_left 0 0 4 7 (-68391421777156) false).map Grid.toRows)
private def box27136_11_gram31_left : Option (Grid 12) := box27136_11_gram31_leftRows.map Grid.ofRows
private theorem box27136_11_gram31_left_eq : splitChild? row27136Orientation.signs box27136_11_gram30_left 0 0 4 7 (-68391421777156) false = box27136_11_gram31_left := by decide +kernel

private def box27136_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram30_left 0 0 4 7 (-68391421777156) true).map Grid.toRows)
private def box27136_11_gram31_right : Option (Grid 12) := box27136_11_gram31_rightRows.map Grid.ofRows
private theorem box27136_11_gram31_right_eq : splitChild? row27136Orientation.signs box27136_11_gram30_left 0 0 4 7 (-68391421777156) true = box27136_11_gram31_right := by decide +kernel

private def box27136_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram31_left.bind (run row27136Orientation.signs 8 0xb1a571a46394a1947194a094a9747043))).map Grid.toRows)
private def box27136_11_gram32_run0 : Option (Grid 12) := box27136_11_gram32_run0Rows.map Grid.ofRows
private theorem box27136_11_gram32_run0_eq : (box27136_11_gram31_left.bind (run row27136Orientation.signs 8 0xb1a571a46394a1947194a094a9747043)) = box27136_11_gram32_run0 := by decide +kernel

private theorem box27136_11_gram32_run : box27136_11_gram31_left.bind (run row27136Orientation.signs 8 0xb1a571a46394a1947194a094a9747043) = box27136_11_gram32_run0 :=
  box27136_11_gram32_run0_eq

private def box27136_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram32_run0 0 0 3 7 (130084915540918) false).map Grid.toRows)
private def box27136_11_gram32_left : Option (Grid 12) := box27136_11_gram32_leftRows.map Grid.ofRows
private theorem box27136_11_gram32_left_eq : splitChild? row27136Orientation.signs box27136_11_gram32_run0 0 0 3 7 (130084915540918) false = box27136_11_gram32_left := by decide +kernel

private def box27136_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram32_run0 0 0 3 7 (130084915540918) true).map Grid.toRows)
private def box27136_11_gram32_right : Option (Grid 12) := box27136_11_gram32_rightRows.map Grid.ofRows
private theorem box27136_11_gram32_right_eq : splitChild? row27136Orientation.signs box27136_11_gram32_run0 0 0 3 7 (130084915540918) true = box27136_11_gram32_right := by decide +kernel

private theorem box27136_11_gram33_run : box27136_11_gram32_left.bind (run row27136Orientation.signs 0 0x0) = box27136_11_gram32_left :=
  run_from_zero row27136Orientation.signs 0 box27136_11_gram32_left

private def box27136_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram32_left 0 0 4 7 (-75540663672499) false).map Grid.toRows)
private def box27136_11_gram33_left : Option (Grid 12) := box27136_11_gram33_leftRows.map Grid.ofRows
private theorem box27136_11_gram33_left_eq : splitChild? row27136Orientation.signs box27136_11_gram32_left 0 0 4 7 (-75540663672499) false = box27136_11_gram33_left := by decide +kernel

private def box27136_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram32_left 0 0 4 7 (-75540663672499) true).map Grid.toRows)
private def box27136_11_gram33_right : Option (Grid 12) := box27136_11_gram33_rightRows.map Grid.ofRows
private theorem box27136_11_gram33_right_eq : splitChild? row27136Orientation.signs box27136_11_gram32_left 0 0 4 7 (-75540663672499) true = box27136_11_gram33_right := by decide +kernel

private def box27136_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram33_left.bind (run row27136Orientation.signs 32 0x706276a960a9a697762161b0a6902190b0a96197b1a56174a6b3b0a3ba5376929271ba51b051612063a960a9b198a6979276a974a1749174a0749783b97381437692607292712190649797a471a4719470949374917490748473b0737043))).map Grid.toRows)
private def box27136_11_gram34_run0 : Option (Grid 12) := box27136_11_gram34_run0Rows.map Grid.ofRows
private theorem box27136_11_gram34_run0_eq : (box27136_11_gram33_left.bind (run row27136Orientation.signs 32 0x706276a960a9a697762161b0a6902190b0a96197b1a56174a6b3b0a3ba5376929271ba51b051612063a960a9b198a6979276a974a1749174a0749783b97381437692607292712190649797a471a4719470949374917490748473b0737043)) = box27136_11_gram34_run0 := by decide +kernel

private def box27136_11_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram34_run0.bind (run row27136Orientation.signs 15 0x706276a960a9a697762161b0a6902190b0a96197b1a56174a6b3b0a3ba53))).map Grid.toRows)
private def box27136_11_gram34_run32 : Option (Grid 12) := box27136_11_gram34_run32Rows.map Grid.ofRows
private theorem box27136_11_gram34_run32_eq : (box27136_11_gram34_run0.bind (run row27136Orientation.signs 15 0x706276a960a9a697762161b0a6902190b0a96197b1a56174a6b3b0a3ba53)) = box27136_11_gram34_run32 := by decide +kernel

private theorem box27136_11_gram34_run : box27136_11_gram33_left.bind (run row27136Orientation.signs 47 0x706276a960a9a697762161b0a6902190b0a96197b1a56174a6b3b0a3ba5376929271ba51b051612063a960a9b198a6979276a974a1749174a0749783b97381437692607292712190649797a471a4719470949374917490748473b0737043) = box27136_11_gram34_run32 :=
  run_from_eq row27136Orientation.signs 32 15 0x706276a960a9a697762161b0a6902190b0a96197b1a56174a6b3b0a3ba5376929271ba51b051612063a960a9b198a6979276a974a1749174a0749783b97381437692607292712190649797a471a4719470949374917490748473b0737043 box27136_11_gram34_run0_eq (box27136_11_gram34_run32_eq)

def box27136_11_gram34 : Tree 12 := .close 47 0x706276a960a9a697762161b0a6902190b0a96197b1a56174a6b3b0a3ba5376929271ba51b051612063a960a9b198a6979276a974a1749174a0749783b97381437692607292712190649797a471a4719470949374917490748473b0737043
private theorem box27136_11_gram34_checked : box27136_11_gram34.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram33_left = true :=
  Tree.checkToFrom_close_eq box27136_11_gram34_run (by decide +kernel)

private def box27136_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram33_right.bind (run row27136Orientation.signs 5 0xb05150a371a4a174a074))).map Grid.toRows)
private def box27136_11_gram35_run0 : Option (Grid 12) := box27136_11_gram35_run0Rows.map Grid.ofRows
private theorem box27136_11_gram35_run0_eq : (box27136_11_gram33_right.bind (run row27136Orientation.signs 5 0xb05150a371a4a174a074)) = box27136_11_gram35_run0 := by decide +kernel

private theorem box27136_11_gram35_run : box27136_11_gram33_right.bind (run row27136Orientation.signs 5 0xb05150a371a4a174a074) = box27136_11_gram35_run0 :=
  box27136_11_gram35_run0_eq

private def box27136_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram35_run0 0 0 3 7 (124503758506576) false).map Grid.toRows)
private def box27136_11_gram35_left : Option (Grid 12) := box27136_11_gram35_leftRows.map Grid.ofRows
private theorem box27136_11_gram35_left_eq : splitChild? row27136Orientation.signs box27136_11_gram35_run0 0 0 3 7 (124503758506576) false = box27136_11_gram35_left := by decide +kernel

private def box27136_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram35_run0 0 0 3 7 (124503758506576) true).map Grid.toRows)
private def box27136_11_gram35_right : Option (Grid 12) := box27136_11_gram35_rightRows.map Grid.ofRows
private theorem box27136_11_gram35_right_eq : splitChild? row27136Orientation.signs box27136_11_gram35_run0 0 0 3 7 (124503758506576) true = box27136_11_gram35_right := by decide +kernel

private def box27136_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram35_left.bind (run row27136Orientation.signs 25 0xb7a4b784ba74b781b7a0b4a0ba40b0a9b498b198a074b9a3b0a38473b073ba5370438471ba517041b198b783b97381737143))).map Grid.toRows)
private def box27136_11_gram36_run0 : Option (Grid 12) := box27136_11_gram36_run0Rows.map Grid.ofRows
private theorem box27136_11_gram36_run0_eq : (box27136_11_gram35_left.bind (run row27136Orientation.signs 25 0xb7a4b784ba74b781b7a0b4a0ba40b0a9b498b198a074b9a3b0a38473b073ba5370438471ba517041b198b783b97381737143)) = box27136_11_gram36_run0 := by decide +kernel

private theorem box27136_11_gram36_run : box27136_11_gram35_left.bind (run row27136Orientation.signs 25 0xb7a4b784ba74b781b7a0b4a0ba40b0a9b498b198a074b9a3b0a38473b073ba5370438471ba517041b198b783b97381737143) = box27136_11_gram36_run0 :=
  box27136_11_gram36_run0_eq

def box27136_11_gram36 : Tree 12 := .close 25 0xb7a4b784ba74b781b7a0b4a0ba40b0a9b498b198a074b9a3b0a38473b073ba5370438471ba517041b198b783b97381737143
private theorem box27136_11_gram36_checked : box27136_11_gram36.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram35_left = true :=
  Tree.checkToFrom_close_eq box27136_11_gram36_run (by decide +kernel)

private def box27136_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram35_right.bind (run row27136Orientation.signs 32 0x20b6b296b096609464726072906270624231219076a960a992a742a7a697a274a6b3769263a063a992a742a7a6976497a2b37692927142312190b2969276a274a6b3b9a3b0a3ba5376929271ba5142312190428063a960a9b198a6979276a974b9a3978382738143904380437692607284919271219032709276a97493749174907484738073714370437692))).map Grid.toRows)
private def box27136_11_gram37_run0 : Option (Grid 12) := box27136_11_gram37_run0Rows.map Grid.ofRows
private theorem box27136_11_gram37_run0_eq : (box27136_11_gram35_right.bind (run row27136Orientation.signs 32 0x20b6b296b096609464726072906270624231219076a960a992a742a7a697a274a6b3769263a063a992a742a7a6976497a2b37692927142312190b2969276a274a6b3b9a3b0a3ba5376929271ba5142312190428063a960a9b198a6979276a974b9a3978382738143904380437692607284919271219032709276a97493749174907484738073714370437692)) = box27136_11_gram37_run0 := by decide +kernel

private def box27136_11_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram37_run0.bind (run row27136Orientation.signs 32 0x20b6b296b096609464726072906270624231219076a960a992a742a7a697a274a6b3769263a063a992a742a7a6976497a2b37692927142312190b2969276a274a6b3b9a3b0a3ba5376929271))).map Grid.toRows)
private def box27136_11_gram37_run32 : Option (Grid 12) := box27136_11_gram37_run32Rows.map Grid.ofRows
private theorem box27136_11_gram37_run32_eq : (box27136_11_gram37_run0.bind (run row27136Orientation.signs 32 0x20b6b296b096609464726072906270624231219076a960a992a742a7a697a274a6b3769263a063a992a742a7a6976497a2b37692927142312190b2969276a274a6b3b9a3b0a3ba5376929271)) = box27136_11_gram37_run32 := by decide +kernel

private def box27136_11_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram37_run32.bind (run row27136Orientation.signs 6 0x20b6b296b096609464726072))).map Grid.toRows)
private def box27136_11_gram37_run64 : Option (Grid 12) := box27136_11_gram37_run64Rows.map Grid.ofRows
private theorem box27136_11_gram37_run64_eq : (box27136_11_gram37_run32.bind (run row27136Orientation.signs 6 0x20b6b296b096609464726072)) = box27136_11_gram37_run64 := by decide +kernel

private theorem box27136_11_gram37_run : box27136_11_gram35_right.bind (run row27136Orientation.signs 70 0x20b6b296b096609464726072906270624231219076a960a992a742a7a697a274a6b3769263a063a992a742a7a6976497a2b37692927142312190b2969276a274a6b3b9a3b0a3ba5376929271ba5142312190428063a960a9b198a6979276a974b9a3978382738143904380437692607284919271219032709276a97493749174907484738073714370437692) = box27136_11_gram37_run64 :=
  run_from_eq row27136Orientation.signs 32 38 0x20b6b296b096609464726072906270624231219076a960a992a742a7a697a274a6b3769263a063a992a742a7a6976497a2b37692927142312190b2969276a274a6b3b9a3b0a3ba5376929271ba5142312190428063a960a9b198a6979276a974b9a3978382738143904380437692607284919271219032709276a97493749174907484738073714370437692 box27136_11_gram37_run0_eq (run_from_eq row27136Orientation.signs 32 6 0x20b6b296b096609464726072906270624231219076a960a992a742a7a697a274a6b3769263a063a992a742a7a6976497a2b37692927142312190b2969276a274a6b3b9a3b0a3ba5376929271 box27136_11_gram37_run32_eq (box27136_11_gram37_run64_eq))

def box27136_11_gram37 : Tree 12 := .close 70 0x20b6b296b096609464726072906270624231219076a960a992a742a7a697a274a6b3769263a063a992a742a7a6976497a2b37692927142312190b2969276a274a6b3b9a3b0a3ba5376929271ba5142312190428063a960a9b198a6979276a974b9a3978382738143904380437692607284919271219032709276a97493749174907484738073714370437692
private theorem box27136_11_gram37_checked : box27136_11_gram37.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram35_right = true :=
  Tree.checkToFrom_close_eq box27136_11_gram37_run (by decide +kernel)

def box27136_11_gram35 : Tree 12 := .split 5 0xb05150a371a4a174a074 3 7 (124503758506576) box27136_11_gram36 box27136_11_gram37
private theorem box27136_11_gram35_checked : box27136_11_gram35.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram33_right = true :=
  Tree.checkToFrom_split_eq box27136_11_gram35_run box27136_11_gram35_left_eq box27136_11_gram35_right_eq box27136_11_gram36_checked box27136_11_gram37_checked

def box27136_11_gram33 : Tree 12 := .split 0 0x0 4 7 (-75540663672499) box27136_11_gram34 box27136_11_gram35
private theorem box27136_11_gram33_checked : box27136_11_gram33.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram32_left = true :=
  Tree.checkToFrom_split_eq box27136_11_gram33_run box27136_11_gram33_left_eq box27136_11_gram33_right_eq box27136_11_gram34_checked box27136_11_gram35_checked

private def box27136_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram32_right.bind (run row27136Orientation.signs 30 0xa29792a6a296a6b3927163a063a9a697a2979276a974a6b39783ba5376926072978192712190974063a9a697a37493749174a0749074817371437043))).map Grid.toRows)
private def box27136_11_gram38_run0 : Option (Grid 12) := box27136_11_gram38_run0Rows.map Grid.ofRows
private theorem box27136_11_gram38_run0_eq : (box27136_11_gram32_right.bind (run row27136Orientation.signs 30 0xa29792a6a296a6b3927163a063a9a697a2979276a974a6b39783ba5376926072978192712190974063a9a697a37493749174a0749074817371437043)) = box27136_11_gram38_run0 := by decide +kernel

private theorem box27136_11_gram38_run : box27136_11_gram32_right.bind (run row27136Orientation.signs 30 0xa29792a6a296a6b3927163a063a9a697a2979276a974a6b39783ba5376926072978192712190974063a9a697a37493749174a0749074817371437043) = box27136_11_gram38_run0 :=
  box27136_11_gram38_run0_eq

def box27136_11_gram38 : Tree 12 := .close 30 0xa29792a6a296a6b3927163a063a9a697a2979276a974a6b39783ba5376926072978192712190974063a9a697a37493749174a0749074817371437043
private theorem box27136_11_gram38_checked : box27136_11_gram38.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box27136_11_gram38_run (by decide +kernel)

def box27136_11_gram32 : Tree 12 := .split 8 0xb1a571a46394a1947194a094a9747043 3 7 (130084915540918) box27136_11_gram33 box27136_11_gram38
private theorem box27136_11_gram32_checked : box27136_11_gram32.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram31_left = true :=
  Tree.checkToFrom_split_eq box27136_11_gram32_run box27136_11_gram32_left_eq box27136_11_gram32_right_eq box27136_11_gram33_checked box27136_11_gram38_checked

private def box27136_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram31_right.bind (run row27136Orientation.signs 3 0x71a4a194a974))).map Grid.toRows)
private def box27136_11_gram39_run0 : Option (Grid 12) := box27136_11_gram39_run0Rows.map Grid.ofRows
private theorem box27136_11_gram39_run0_eq : (box27136_11_gram31_right.bind (run row27136Orientation.signs 3 0x71a4a194a974)) = box27136_11_gram39_run0 := by decide +kernel

private theorem box27136_11_gram39_run : box27136_11_gram31_right.bind (run row27136Orientation.signs 3 0x71a4a194a974) = box27136_11_gram39_run0 :=
  box27136_11_gram39_run0_eq

private def box27136_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram39_run0 0 0 3 7 (130084915540918) false).map Grid.toRows)
private def box27136_11_gram39_left : Option (Grid 12) := box27136_11_gram39_leftRows.map Grid.ofRows
private theorem box27136_11_gram39_left_eq : splitChild? row27136Orientation.signs box27136_11_gram39_run0 0 0 3 7 (130084915540918) false = box27136_11_gram39_left := by decide +kernel

private def box27136_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram39_run0 0 0 3 7 (130084915540918) true).map Grid.toRows)
private def box27136_11_gram39_right : Option (Grid 12) := box27136_11_gram39_rightRows.map Grid.ofRows
private theorem box27136_11_gram39_right_eq : splitChild? row27136Orientation.signs box27136_11_gram39_run0 0 0 3 7 (130084915540918) true = box27136_11_gram39_right := by decide +kernel

private def box27136_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram39_left.bind (run row27136Orientation.signs 6 0x21808043b973847382738073))).map Grid.toRows)
private def box27136_11_gram40_run0 : Option (Grid 12) := box27136_11_gram40_run0Rows.map Grid.ofRows
private theorem box27136_11_gram40_run0_eq : (box27136_11_gram39_left.bind (run row27136Orientation.signs 6 0x21808043b973847382738073)) = box27136_11_gram40_run0 := by decide +kernel

private theorem box27136_11_gram40_run : box27136_11_gram39_left.bind (run row27136Orientation.signs 6 0x21808043b973847382738073) = box27136_11_gram40_run0 :=
  box27136_11_gram40_run0_eq

private def box27136_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram40_run0 0 0 4 7 (-61242179881813) false).map Grid.toRows)
private def box27136_11_gram40_left : Option (Grid 12) := box27136_11_gram40_leftRows.map Grid.ofRows
private theorem box27136_11_gram40_left_eq : splitChild? row27136Orientation.signs box27136_11_gram40_run0 0 0 4 7 (-61242179881813) false = box27136_11_gram40_left := by decide +kernel

private def box27136_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram40_run0 0 0 4 7 (-61242179881813) true).map Grid.toRows)
private def box27136_11_gram40_right : Option (Grid 12) := box27136_11_gram40_rightRows.map Grid.ofRows
private theorem box27136_11_gram40_right_eq : splitChild? row27136Orientation.signs box27136_11_gram40_run0 0 0 4 7 (-61242179881813) true = box27136_11_gram40_right := by decide +kernel

private def box27136_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram40_left.bind (run row27136Orientation.signs 32 0x9074906464726072706276a960a942a7a6976497a296a274a6b3762163a061a992a742a7a6976197a974a274a6b3a2b39781762161b063a060a942a7a6976197b296a974a274a6b3a2b3b9a3b07381439781847192714271b721762161b02180637063a9b0a960a9a6976197b29661b5b1a5a9749074a6b3b9a3b073ba538143769263726072b781978184719271827121803270a340b198a69770a4a974a074b9a3b0a3b08382738073ba53814380437043978184718271ba51a041704142803210b1986394a1749174b97381737143b1a571a4719493748473))).map Grid.toRows)
private def box27136_11_gram41_run0 : Option (Grid 12) := box27136_11_gram41_run0Rows.map Grid.ofRows
private theorem box27136_11_gram41_run0_eq : (box27136_11_gram40_left.bind (run row27136Orientation.signs 32 0x9074906464726072706276a960a942a7a6976497a296a274a6b3762163a061a992a742a7a6976197a974a274a6b3a2b39781762161b063a060a942a7a6976197b296a974a274a6b3a2b3b9a3b07381439781847192714271b721762161b02180637063a9b0a960a9a6976197b29661b5b1a5a9749074a6b3b9a3b073ba538143769263726072b781978184719271827121803270a340b198a69770a4a974a074b9a3b0a3b08382738073ba53814380437043978184718271ba51a041704142803210b1986394a1749174b97381737143b1a571a4719493748473)) = box27136_11_gram41_run0 := by decide +kernel

private def box27136_11_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram41_run0.bind (run row27136Orientation.signs 32 0x9074906464726072706276a960a942a7a6976497a296a274a6b3762163a061a992a742a7a6976197a974a274a6b3a2b39781762161b063a060a942a7a6976197b296a974a274a6b3a2b3b9a3b07381439781847192714271b721762161b02180637063a9b0a960a9a6976197b29661b5b1a5a9749074a6b3b9a3b073ba538143769263726072b781978184719271827121803270a340b198a697))).map Grid.toRows)
private def box27136_11_gram41_run32 : Option (Grid 12) := box27136_11_gram41_run32Rows.map Grid.ofRows
private theorem box27136_11_gram41_run32_eq : (box27136_11_gram41_run0.bind (run row27136Orientation.signs 32 0x9074906464726072706276a960a942a7a6976497a296a274a6b3762163a061a992a742a7a6976197a974a274a6b3a2b39781762161b063a060a942a7a6976197b296a974a274a6b3a2b3b9a3b07381439781847192714271b721762161b02180637063a9b0a960a9a6976197b29661b5b1a5a9749074a6b3b9a3b073ba538143769263726072b781978184719271827121803270a340b198a697)) = box27136_11_gram41_run32 := by decide +kernel

private def box27136_11_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram41_run32.bind (run row27136Orientation.signs 32 0x9074906464726072706276a960a942a7a6976497a296a274a6b3762163a061a992a742a7a6976197a974a274a6b3a2b39781762161b063a060a942a7a6976197b296a974a274a6b3a2b3b9a3b07381439781847192714271b721))).map Grid.toRows)
private def box27136_11_gram41_run64 : Option (Grid 12) := box27136_11_gram41_run64Rows.map Grid.ofRows
private theorem box27136_11_gram41_run64_eq : (box27136_11_gram41_run32.bind (run row27136Orientation.signs 32 0x9074906464726072706276a960a942a7a6976497a296a274a6b3762163a061a992a742a7a6976197a974a274a6b3a2b39781762161b063a060a942a7a6976197b296a974a274a6b3a2b3b9a3b07381439781847192714271b721)) = box27136_11_gram41_run64 := by decide +kernel

private def box27136_11_gram41_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram41_run64.bind (run row27136Orientation.signs 13 0x9074906464726072706276a960a942a7a6976497a296a274a6b3))).map Grid.toRows)
private def box27136_11_gram41_run96 : Option (Grid 12) := box27136_11_gram41_run96Rows.map Grid.ofRows
private theorem box27136_11_gram41_run96_eq : (box27136_11_gram41_run64.bind (run row27136Orientation.signs 13 0x9074906464726072706276a960a942a7a6976497a296a274a6b3)) = box27136_11_gram41_run96 := by decide +kernel

private theorem box27136_11_gram41_run : box27136_11_gram40_left.bind (run row27136Orientation.signs 109 0x9074906464726072706276a960a942a7a6976497a296a274a6b3762163a061a992a742a7a6976197a974a274a6b3a2b39781762161b063a060a942a7a6976197b296a974a274a6b3a2b3b9a3b07381439781847192714271b721762161b02180637063a9b0a960a9a6976197b29661b5b1a5a9749074a6b3b9a3b073ba538143769263726072b781978184719271827121803270a340b198a69770a4a974a074b9a3b0a3b08382738073ba53814380437043978184718271ba51a041704142803210b1986394a1749174b97381737143b1a571a4719493748473) = box27136_11_gram41_run96 :=
  run_from_eq row27136Orientation.signs 32 77 0x9074906464726072706276a960a942a7a6976497a296a274a6b3762163a061a992a742a7a6976197a974a274a6b3a2b39781762161b063a060a942a7a6976197b296a974a274a6b3a2b3b9a3b07381439781847192714271b721762161b02180637063a9b0a960a9a6976197b29661b5b1a5a9749074a6b3b9a3b073ba538143769263726072b781978184719271827121803270a340b198a69770a4a974a074b9a3b0a3b08382738073ba53814380437043978184718271ba51a041704142803210b1986394a1749174b97381737143b1a571a4719493748473 box27136_11_gram41_run0_eq (run_from_eq row27136Orientation.signs 32 45 0x9074906464726072706276a960a942a7a6976497a296a274a6b3762163a061a992a742a7a6976197a974a274a6b3a2b39781762161b063a060a942a7a6976197b296a974a274a6b3a2b3b9a3b07381439781847192714271b721762161b02180637063a9b0a960a9a6976197b29661b5b1a5a9749074a6b3b9a3b073ba538143769263726072b781978184719271827121803270a340b198a697 box27136_11_gram41_run32_eq (run_from_eq row27136Orientation.signs 32 13 0x9074906464726072706276a960a942a7a6976497a296a274a6b3762163a061a992a742a7a6976197a974a274a6b3a2b39781762161b063a060a942a7a6976197b296a974a274a6b3a2b3b9a3b07381439781847192714271b721 box27136_11_gram41_run64_eq (box27136_11_gram41_run96_eq)))

def box27136_11_gram41 : Tree 12 := .close 109 0x9074906464726072706276a960a942a7a6976497a296a274a6b3762163a061a992a742a7a6976197a974a274a6b3a2b39781762161b063a060a942a7a6976197b296a974a274a6b3a2b3b9a3b07381439781847192714271b721762161b02180637063a9b0a960a9a6976197b29661b5b1a5a9749074a6b3b9a3b073ba538143769263726072b781978184719271827121803270a340b198a69770a4a974a074b9a3b0a3b08382738073ba53814380437043978184718271ba51a041704142803210b1986394a1749174b97381737143b1a571a4719493748473
private theorem box27136_11_gram41_checked : box27136_11_gram41.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram40_left = true :=
  Tree.checkToFrom_close_eq box27136_11_gram41_run (by decide +kernel)

private def box27136_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram40_right.bind (run row27136Orientation.signs 32 0xba74b4a3ba535341b721b7a0b410b3a9b0a9b498b198b296b1a570a4a974a37493749174a0749074b9a354a3b0a38473ba5354a19781928184718271ba51a341a0412180b198b087b1a571a4a9749374a1748173807371437043))).map Grid.toRows)
private def box27136_11_gram42_run0 : Option (Grid 12) := box27136_11_gram42_run0Rows.map Grid.ofRows
private theorem box27136_11_gram42_run0_eq : (box27136_11_gram40_right.bind (run row27136Orientation.signs 32 0xba74b4a3ba535341b721b7a0b410b3a9b0a9b498b198b296b1a570a4a974a37493749174a0749074b9a354a3b0a38473ba5354a19781928184718271ba51a341a0412180b198b087b1a571a4a9749374a1748173807371437043)) = box27136_11_gram42_run0 := by decide +kernel

private def box27136_11_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram42_run0.bind (run row27136Orientation.signs 13 0xba74b4a3ba535341b721b7a0b410b3a9b0a9b498b198b296b1a5))).map Grid.toRows)
private def box27136_11_gram42_run32 : Option (Grid 12) := box27136_11_gram42_run32Rows.map Grid.ofRows
private theorem box27136_11_gram42_run32_eq : (box27136_11_gram42_run0.bind (run row27136Orientation.signs 13 0xba74b4a3ba535341b721b7a0b410b3a9b0a9b498b198b296b1a5)) = box27136_11_gram42_run32 := by decide +kernel

private theorem box27136_11_gram42_run : box27136_11_gram40_right.bind (run row27136Orientation.signs 45 0xba74b4a3ba535341b721b7a0b410b3a9b0a9b498b198b296b1a570a4a974a37493749174a0749074b9a354a3b0a38473ba5354a19781928184718271ba51a341a0412180b198b087b1a571a4a9749374a1748173807371437043) = box27136_11_gram42_run32 :=
  run_from_eq row27136Orientation.signs 32 13 0xba74b4a3ba535341b721b7a0b410b3a9b0a9b498b198b296b1a570a4a974a37493749174a0749074b9a354a3b0a38473ba5354a19781928184718271ba51a341a0412180b198b087b1a571a4a9749374a1748173807371437043 box27136_11_gram42_run0_eq (box27136_11_gram42_run32_eq)

def box27136_11_gram42 : Tree 12 := .close 45 0xba74b4a3ba535341b721b7a0b410b3a9b0a9b498b198b296b1a570a4a974a37493749174a0749074b9a354a3b0a38473ba5354a19781928184718271ba51a341a0412180b198b087b1a571a4a9749374a1748173807371437043
private theorem box27136_11_gram42_checked : box27136_11_gram42.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram40_right = true :=
  Tree.checkToFrom_close_eq box27136_11_gram42_run (by decide +kernel)

def box27136_11_gram40 : Tree 12 := .split 6 0x21808043b973847382738073 4 7 (-61242179881813) box27136_11_gram41 box27136_11_gram42
private theorem box27136_11_gram40_checked : box27136_11_gram40.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram39_left = true :=
  Tree.checkToFrom_split_eq box27136_11_gram40_run box27136_11_gram40_left_eq box27136_11_gram40_right_eq box27136_11_gram41_checked box27136_11_gram42_checked

private def box27136_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram39_right.bind (run row27136Orientation.signs 4 0x6072a04182737043))).map Grid.toRows)
private def box27136_11_gram43_run0 : Option (Grid 12) := box27136_11_gram43_run0Rows.map Grid.ofRows
private theorem box27136_11_gram43_run0_eq : (box27136_11_gram39_right.bind (run row27136Orientation.signs 4 0x6072a04182737043)) = box27136_11_gram43_run0 := by decide +kernel

private theorem box27136_11_gram43_run : box27136_11_gram39_right.bind (run row27136Orientation.signs 4 0x6072a04182737043) = box27136_11_gram43_run0 :=
  box27136_11_gram43_run0_eq

private def box27136_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram43_run0 0 0 4 7 (-61242179881813) false).map Grid.toRows)
private def box27136_11_gram43_left : Option (Grid 12) := box27136_11_gram43_leftRows.map Grid.ofRows
private theorem box27136_11_gram43_left_eq : splitChild? row27136Orientation.signs box27136_11_gram43_run0 0 0 4 7 (-61242179881813) false = box27136_11_gram43_left := by decide +kernel

private def box27136_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram43_run0 0 0 4 7 (-61242179881813) true).map Grid.toRows)
private def box27136_11_gram43_right : Option (Grid 12) := box27136_11_gram43_rightRows.map Grid.ofRows
private theorem box27136_11_gram43_right_eq : splitChild? row27136Orientation.signs box27136_11_gram43_run0 0 0 4 7 (-61242179881813) true = box27136_11_gram43_right := by decide +kernel

private def box27136_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram43_left.bind (run row27136Orientation.signs 8 0x60722180639471949374907480737043))).map Grid.toRows)
private def box27136_11_gram44_run0 : Option (Grid 12) := box27136_11_gram44_run0Rows.map Grid.ofRows
private theorem box27136_11_gram44_run0_eq : (box27136_11_gram43_left.bind (run row27136Orientation.signs 8 0x60722180639471949374907480737043)) = box27136_11_gram44_run0 := by decide +kernel

private theorem box27136_11_gram44_run : box27136_11_gram43_left.bind (run row27136Orientation.signs 8 0x60722180639471949374907480737043) = box27136_11_gram44_run0 :=
  box27136_11_gram44_run0_eq

private def box27136_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram44_run0 0 0 3 7 (135666072575260) false).map Grid.toRows)
private def box27136_11_gram44_left : Option (Grid 12) := box27136_11_gram44_leftRows.map Grid.ofRows
private theorem box27136_11_gram44_left_eq : splitChild? row27136Orientation.signs box27136_11_gram44_run0 0 0 3 7 (135666072575260) false = box27136_11_gram44_left := by decide +kernel

private def box27136_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram44_run0 0 0 3 7 (135666072575260) true).map Grid.toRows)
private def box27136_11_gram44_right : Option (Grid 12) := box27136_11_gram44_rightRows.map Grid.ofRows
private theorem box27136_11_gram44_right_eq : splitChild? row27136Orientation.signs box27136_11_gram44_run0 0 0 3 7 (135666072575260) true = box27136_11_gram44_right := by decide +kernel

private def box27136_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram44_left.bind (run row27136Orientation.signs 11 0x76929271219092767692927121909271917497837143))).map Grid.toRows)
private def box27136_11_gram45_run0 : Option (Grid 12) := box27136_11_gram45_run0Rows.map Grid.ofRows
private theorem box27136_11_gram45_run0_eq : (box27136_11_gram44_left.bind (run row27136Orientation.signs 11 0x76929271219092767692927121909271917497837143)) = box27136_11_gram45_run0 := by decide +kernel

private theorem box27136_11_gram45_run : box27136_11_gram44_left.bind (run row27136Orientation.signs 11 0x76929271219092767692927121909271917497837143) = box27136_11_gram45_run0 :=
  box27136_11_gram45_run0_eq

private def box27136_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram45_run0 0 0 4 7 (-64816800829485) false).map Grid.toRows)
private def box27136_11_gram45_left : Option (Grid 12) := box27136_11_gram45_leftRows.map Grid.ofRows
private theorem box27136_11_gram45_left_eq : splitChild? row27136Orientation.signs box27136_11_gram45_run0 0 0 4 7 (-64816800829485) false = box27136_11_gram45_left := by decide +kernel

private def box27136_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram45_run0 0 0 4 7 (-64816800829485) true).map Grid.toRows)
private def box27136_11_gram45_right : Option (Grid 12) := box27136_11_gram45_rightRows.map Grid.ofRows
private theorem box27136_11_gram45_right_eq : splitChild? row27136Orientation.signs box27136_11_gram45_run0 0 0 4 7 (-64816800829485) true = box27136_11_gram45_right := by decide +kernel

private def box27136_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram45_left.bind (run row27136Orientation.signs 32 0x4096907676a46094607290627062927164a0a690762076a960a9a6976497a974a6b39783ba5376926072978192712190637063a960a9a6977194a974a37493749174a0749074817371437043))).map Grid.toRows)
private def box27136_11_gram46_run0 : Option (Grid 12) := box27136_11_gram46_run0Rows.map Grid.ofRows
private theorem box27136_11_gram46_run0_eq : (box27136_11_gram45_left.bind (run row27136Orientation.signs 32 0x4096907676a46094607290627062927164a0a690762076a960a9a6976497a974a6b39783ba5376926072978192712190637063a960a9a6977194a974a37493749174a0749074817371437043)) = box27136_11_gram46_run0 := by decide +kernel

private def box27136_11_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram46_run0.bind (run row27136Orientation.signs 6 0x4096907676a4609460729062))).map Grid.toRows)
private def box27136_11_gram46_run32 : Option (Grid 12) := box27136_11_gram46_run32Rows.map Grid.ofRows
private theorem box27136_11_gram46_run32_eq : (box27136_11_gram46_run0.bind (run row27136Orientation.signs 6 0x4096907676a4609460729062)) = box27136_11_gram46_run32 := by decide +kernel

private theorem box27136_11_gram46_run : box27136_11_gram45_left.bind (run row27136Orientation.signs 38 0x4096907676a46094607290627062927164a0a690762076a960a9a6976497a974a6b39783ba5376926072978192712190637063a960a9a6977194a974a37493749174a0749074817371437043) = box27136_11_gram46_run32 :=
  run_from_eq row27136Orientation.signs 32 6 0x4096907676a46094607290627062927164a0a690762076a960a9a6976497a974a6b39783ba5376926072978192712190637063a960a9a6977194a974a37493749174a0749074817371437043 box27136_11_gram46_run0_eq (box27136_11_gram46_run32_eq)

def box27136_11_gram46 : Tree 12 := .close 38 0x4096907676a46094607290627062927164a0a690762076a960a9a6976497a974a6b39783ba5376926072978192712190637063a960a9a6977194a974a37493749174a0749074817371437043
private theorem box27136_11_gram46_checked : box27136_11_gram46.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram45_left = true :=
  Tree.checkToFrom_close_eq box27136_11_gram46_run (by decide +kernel)

private def box27136_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram45_right.bind (run row27136Orientation.signs 2 0xb9a3a974))).map Grid.toRows)
private def box27136_11_gram47_run0 : Option (Grid 12) := box27136_11_gram47_run0Rows.map Grid.ofRows
private theorem box27136_11_gram47_run0_eq : (box27136_11_gram45_right.bind (run row27136Orientation.signs 2 0xb9a3a974)) = box27136_11_gram47_run0 := by decide +kernel

private theorem box27136_11_gram47_run : box27136_11_gram45_right.bind (run row27136Orientation.signs 2 0xb9a3a974) = box27136_11_gram47_run0 :=
  box27136_11_gram47_run0_eq

private def box27136_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram47_run0 0 0 3 7 (132875494058089) false).map Grid.toRows)
private def box27136_11_gram47_left : Option (Grid 12) := box27136_11_gram47_leftRows.map Grid.ofRows
private theorem box27136_11_gram47_left_eq : splitChild? row27136Orientation.signs box27136_11_gram47_run0 0 0 3 7 (132875494058089) false = box27136_11_gram47_left := by decide +kernel

private def box27136_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram47_run0 0 0 3 7 (132875494058089) true).map Grid.toRows)
private def box27136_11_gram47_right : Option (Grid 12) := box27136_11_gram47_rightRows.map Grid.ofRows
private theorem box27136_11_gram47_right_eq : splitChild? row27136Orientation.signs box27136_11_gram47_run0 0 0 3 7 (132875494058089) true = box27136_11_gram47_right := by decide +kernel

private def box27136_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram47_left.bind (run row27136Orientation.signs 26 0xa297a2969276a694a974a6b3ba53769264929781928182714271ba512180637063a9b198a697a174978382738173807371437043))).map Grid.toRows)
private def box27136_11_gram48_run0 : Option (Grid 12) := box27136_11_gram48_run0Rows.map Grid.ofRows
private theorem box27136_11_gram48_run0_eq : (box27136_11_gram47_left.bind (run row27136Orientation.signs 26 0xa297a2969276a694a974a6b3ba53769264929781928182714271ba512180637063a9b198a697a174978382738173807371437043)) = box27136_11_gram48_run0 := by decide +kernel

private theorem box27136_11_gram48_run : box27136_11_gram47_left.bind (run row27136Orientation.signs 26 0xa297a2969276a694a974a6b3ba53769264929781928182714271ba512180637063a9b198a697a174978382738173807371437043) = box27136_11_gram48_run0 :=
  box27136_11_gram48_run0_eq

def box27136_11_gram48 : Tree 12 := .close 26 0xa297a2969276a694a974a6b3ba53769264929781928182714271ba512180637063a9b198a697a174978382738173807371437043
private theorem box27136_11_gram48_checked : box27136_11_gram48.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram47_left = true :=
  Tree.checkToFrom_close_eq box27136_11_gram48_run (by decide +kernel)

private def box27136_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram47_right.bind (run row27136Orientation.signs 22 0xb2a9a297b2969276a974b9a3ba5376929781928182712180a34071408130a974a374a0749783807371437043))).map Grid.toRows)
private def box27136_11_gram49_run0 : Option (Grid 12) := box27136_11_gram49_run0Rows.map Grid.ofRows
private theorem box27136_11_gram49_run0_eq : (box27136_11_gram47_right.bind (run row27136Orientation.signs 22 0xb2a9a297b2969276a974b9a3ba5376929781928182712180a34071408130a974a374a0749783807371437043)) = box27136_11_gram49_run0 := by decide +kernel

private theorem box27136_11_gram49_run : box27136_11_gram47_right.bind (run row27136Orientation.signs 22 0xb2a9a297b2969276a974b9a3ba5376929781928182712180a34071408130a974a374a0749783807371437043) = box27136_11_gram49_run0 :=
  box27136_11_gram49_run0_eq

def box27136_11_gram49 : Tree 12 := .close 22 0xb2a9a297b2969276a974b9a3ba5376929781928182712180a34071408130a974a374a0749783807371437043
private theorem box27136_11_gram49_checked : box27136_11_gram49.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram47_right = true :=
  Tree.checkToFrom_close_eq box27136_11_gram49_run (by decide +kernel)

def box27136_11_gram47 : Tree 12 := .split 2 0xb9a3a974 3 7 (132875494058089) box27136_11_gram48 box27136_11_gram49
private theorem box27136_11_gram47_checked : box27136_11_gram47.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram45_right = true :=
  Tree.checkToFrom_split_eq box27136_11_gram47_run box27136_11_gram47_left_eq box27136_11_gram47_right_eq box27136_11_gram48_checked box27136_11_gram49_checked

def box27136_11_gram45 : Tree 12 := .split 11 0x76929271219092767692927121909271917497837143 4 7 (-64816800829485) box27136_11_gram46 box27136_11_gram47
private theorem box27136_11_gram45_checked : box27136_11_gram45.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram44_left = true :=
  Tree.checkToFrom_split_eq box27136_11_gram45_run box27136_11_gram45_left_eq box27136_11_gram45_right_eq box27136_11_gram46_checked box27136_11_gram47_checked

private def box27136_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram44_right.bind (run row27136Orientation.signs 21 0x732032baa297b2969276a974b9a3ba5376929781928182712180a974a374937491748173807371437043))).map Grid.toRows)
private def box27136_11_gram50_run0 : Option (Grid 12) := box27136_11_gram50_run0Rows.map Grid.ofRows
private theorem box27136_11_gram50_run0_eq : (box27136_11_gram44_right.bind (run row27136Orientation.signs 21 0x732032baa297b2969276a974b9a3ba5376929781928182712180a974a374937491748173807371437043)) = box27136_11_gram50_run0 := by decide +kernel

private theorem box27136_11_gram50_run : box27136_11_gram44_right.bind (run row27136Orientation.signs 21 0x732032baa297b2969276a974b9a3ba5376929781928182712180a974a374937491748173807371437043) = box27136_11_gram50_run0 :=
  box27136_11_gram50_run0_eq

def box27136_11_gram50 : Tree 12 := .close 21 0x732032baa297b2969276a974b9a3ba5376929781928182712180a974a374937491748173807371437043
private theorem box27136_11_gram50_checked : box27136_11_gram50.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram44_right = true :=
  Tree.checkToFrom_close_eq box27136_11_gram50_run (by decide +kernel)

def box27136_11_gram44 : Tree 12 := .split 8 0x60722180639471949374907480737043 3 7 (135666072575260) box27136_11_gram45 box27136_11_gram50
private theorem box27136_11_gram44_checked : box27136_11_gram44.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram43_left = true :=
  Tree.checkToFrom_split_eq box27136_11_gram44_run box27136_11_gram44_left_eq box27136_11_gram44_right_eq box27136_11_gram45_checked box27136_11_gram50_checked

private def box27136_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram43_right.bind (run row27136Orientation.signs 2 0xa041a174))).map Grid.toRows)
private def box27136_11_gram51_run0 : Option (Grid 12) := box27136_11_gram51_run0Rows.map Grid.ofRows
private theorem box27136_11_gram51_run0_eq : (box27136_11_gram43_right.bind (run row27136Orientation.signs 2 0xa041a174)) = box27136_11_gram51_run0 := by decide +kernel

private theorem box27136_11_gram51_run : box27136_11_gram43_right.bind (run row27136Orientation.signs 2 0xa041a174) = box27136_11_gram51_run0 :=
  box27136_11_gram51_run0_eq

private def box27136_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram51_run0 0 0 3 7 (135666072575260) false).map Grid.toRows)
private def box27136_11_gram51_left : Option (Grid 12) := box27136_11_gram51_leftRows.map Grid.ofRows
private theorem box27136_11_gram51_left_eq : splitChild? row27136Orientation.signs box27136_11_gram51_run0 0 0 3 7 (135666072575260) false = box27136_11_gram51_left := by decide +kernel

private def box27136_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram51_run0 0 0 3 7 (135666072575260) true).map Grid.toRows)
private def box27136_11_gram51_right : Option (Grid 12) := box27136_11_gram51_rightRows.map Grid.ofRows
private theorem box27136_11_gram51_right_eq : splitChild? row27136Orientation.signs box27136_11_gram51_run0 0 0 3 7 (135666072575260) true = box27136_11_gram51_right := by decide +kernel

private def box27136_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram51_left.bind (run row27136Orientation.signs 32 0x742042bab49842a7a2974297b296a2969276b4a5a974a6b3b9a3ba537692978192818271ba512180637063a960a9b198a69763949384a974847381437692b98254a19781928182712180a3408430a1749174a07484738173807371437043))).map Grid.toRows)
private def box27136_11_gram52_run0 : Option (Grid 12) := box27136_11_gram52_run0Rows.map Grid.ofRows
private theorem box27136_11_gram52_run0_eq : (box27136_11_gram51_left.bind (run row27136Orientation.signs 32 0x742042bab49842a7a2974297b296a2969276b4a5a974a6b3b9a3ba537692978192818271ba512180637063a960a9b198a69763949384a974847381437692b98254a19781928182712180a3408430a1749174a07484738173807371437043)) = box27136_11_gram52_run0 := by decide +kernel

private def box27136_11_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram52_run0.bind (run row27136Orientation.signs 15 0x742042bab49842a7a2974297b296a2969276b4a5a974a6b3b9a3ba537692))).map Grid.toRows)
private def box27136_11_gram52_run32 : Option (Grid 12) := box27136_11_gram52_run32Rows.map Grid.ofRows
private theorem box27136_11_gram52_run32_eq : (box27136_11_gram52_run0.bind (run row27136Orientation.signs 15 0x742042bab49842a7a2974297b296a2969276b4a5a974a6b3b9a3ba537692)) = box27136_11_gram52_run32 := by decide +kernel

private theorem box27136_11_gram52_run : box27136_11_gram51_left.bind (run row27136Orientation.signs 47 0x742042bab49842a7a2974297b296a2969276b4a5a974a6b3b9a3ba537692978192818271ba512180637063a960a9b198a69763949384a974847381437692b98254a19781928182712180a3408430a1749174a07484738173807371437043) = box27136_11_gram52_run32 :=
  run_from_eq row27136Orientation.signs 32 15 0x742042bab49842a7a2974297b296a2969276b4a5a974a6b3b9a3ba537692978192818271ba512180637063a960a9b198a69763949384a974847381437692b98254a19781928182712180a3408430a1749174a07484738173807371437043 box27136_11_gram52_run0_eq (box27136_11_gram52_run32_eq)

def box27136_11_gram52 : Tree 12 := .close 47 0x742042bab49842a7a2974297b296a2969276b4a5a974a6b3b9a3ba537692978192818271ba512180637063a960a9b198a69763949384a974847381437692b98254a19781928182712180a3408430a1749174a07484738173807371437043
private theorem box27136_11_gram52_checked : box27136_11_gram52.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram51_left = true :=
  Tree.checkToFrom_close_eq box27136_11_gram52_run (by decide +kernel)

private def box27136_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram51_right.bind (run row27136Orientation.signs 9 0x607282712180639493748473807371437043))).map Grid.toRows)
private def box27136_11_gram53_run0 : Option (Grid 12) := box27136_11_gram53_run0Rows.map Grid.ofRows
private theorem box27136_11_gram53_run0_eq : (box27136_11_gram51_right.bind (run row27136Orientation.signs 9 0x607282712180639493748473807371437043)) = box27136_11_gram53_run0 := by decide +kernel

private theorem box27136_11_gram53_run : box27136_11_gram51_right.bind (run row27136Orientation.signs 9 0x607282712180639493748473807371437043) = box27136_11_gram53_run0 :=
  box27136_11_gram53_run0_eq

private def box27136_11_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram53_run0 0 0 4 7 (-57667558934142) false).map Grid.toRows)
private def box27136_11_gram53_left : Option (Grid 12) := box27136_11_gram53_leftRows.map Grid.ofRows
private theorem box27136_11_gram53_left_eq : splitChild? row27136Orientation.signs box27136_11_gram53_run0 0 0 4 7 (-57667558934142) false = box27136_11_gram53_left := by decide +kernel

private def box27136_11_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram53_run0 0 0 4 7 (-57667558934142) true).map Grid.toRows)
private def box27136_11_gram53_right : Option (Grid 12) := box27136_11_gram53_rightRows.map Grid.ofRows
private theorem box27136_11_gram53_right_eq : splitChild? row27136Orientation.signs box27136_11_gram53_run0 0 0 4 7 (-57667558934142) true = box27136_11_gram53_right := by decide +kernel

private def box27136_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram53_left.bind (run row27136Orientation.signs 29 0x706276a960a9a697a6b363a0762063a960a9a697a974a6b3ba53769260729781928182712180a697a3749174a074907481738073714370437140))).map Grid.toRows)
private def box27136_11_gram54_run0 : Option (Grid 12) := box27136_11_gram54_run0Rows.map Grid.ofRows
private theorem box27136_11_gram54_run0_eq : (box27136_11_gram53_left.bind (run row27136Orientation.signs 29 0x706276a960a9a697a6b363a0762063a960a9a697a974a6b3ba53769260729781928182712180a697a3749174a074907481738073714370437140)) = box27136_11_gram54_run0 := by decide +kernel

private theorem box27136_11_gram54_run : box27136_11_gram53_left.bind (run row27136Orientation.signs 29 0x706276a960a9a697a6b363a0762063a960a9a697a974a6b3ba53769260729781928182712180a697a3749174a074907481738073714370437140) = box27136_11_gram54_run0 :=
  box27136_11_gram54_run0_eq

def box27136_11_gram54 : Tree 12 := .close 29 0x706276a960a9a697a6b363a0762063a960a9a697a974a6b3ba53769260729781928182712180a697a3749174a074907481738073714370437140
private theorem box27136_11_gram54_checked : box27136_11_gram54.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram53_left = true :=
  Tree.checkToFrom_close_eq box27136_11_gram54_run (by decide +kernel)

private def box27136_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram53_right.bind (run row27136Orientation.signs 32 0x642042ba60a9a2b8b498a6976497a2974297b2969276a974a8749074a6b3b9a38473ba53769297819281847182714271a34142312180a840a6979276a974a374a1749174a0748173807371437043769292717140))).map Grid.toRows)
private def box27136_11_gram55_run0 : Option (Grid 12) := box27136_11_gram55_run0Rows.map Grid.ofRows
private theorem box27136_11_gram55_run0_eq : (box27136_11_gram53_right.bind (run row27136Orientation.signs 32 0x642042ba60a9a2b8b498a6976497a2974297b2969276a974a8749074a6b3b9a38473ba53769297819281847182714271a34142312180a840a6979276a974a374a1749174a0748173807371437043769292717140)) = box27136_11_gram55_run0 := by decide +kernel

private def box27136_11_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram55_run0.bind (run row27136Orientation.signs 10 0x642042ba60a9a2b8b498a6976497a2974297b296))).map Grid.toRows)
private def box27136_11_gram55_run32 : Option (Grid 12) := box27136_11_gram55_run32Rows.map Grid.ofRows
private theorem box27136_11_gram55_run32_eq : (box27136_11_gram55_run0.bind (run row27136Orientation.signs 10 0x642042ba60a9a2b8b498a6976497a2974297b296)) = box27136_11_gram55_run32 := by decide +kernel

private theorem box27136_11_gram55_run : box27136_11_gram53_right.bind (run row27136Orientation.signs 42 0x642042ba60a9a2b8b498a6976497a2974297b2969276a974a8749074a6b3b9a38473ba53769297819281847182714271a34142312180a840a6979276a974a374a1749174a0748173807371437043769292717140) = box27136_11_gram55_run32 :=
  run_from_eq row27136Orientation.signs 32 10 0x642042ba60a9a2b8b498a6976497a2974297b2969276a974a8749074a6b3b9a38473ba53769297819281847182714271a34142312180a840a6979276a974a374a1749174a0748173807371437043769292717140 box27136_11_gram55_run0_eq (box27136_11_gram55_run32_eq)

def box27136_11_gram55 : Tree 12 := .close 42 0x642042ba60a9a2b8b498a6976497a2974297b2969276a974a8749074a6b3b9a38473ba53769297819281847182714271a34142312180a840a6979276a974a374a1749174a0748173807371437043769292717140
private theorem box27136_11_gram55_checked : box27136_11_gram55.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram53_right = true :=
  Tree.checkToFrom_close_eq box27136_11_gram55_run (by decide +kernel)

def box27136_11_gram53 : Tree 12 := .split 9 0x607282712180639493748473807371437043 4 7 (-57667558934142) box27136_11_gram54 box27136_11_gram55
private theorem box27136_11_gram53_checked : box27136_11_gram53.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram51_right = true :=
  Tree.checkToFrom_split_eq box27136_11_gram53_run box27136_11_gram53_left_eq box27136_11_gram53_right_eq box27136_11_gram54_checked box27136_11_gram55_checked

def box27136_11_gram51 : Tree 12 := .split 2 0xa041a174 3 7 (135666072575260) box27136_11_gram52 box27136_11_gram53
private theorem box27136_11_gram51_checked : box27136_11_gram51.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram43_right = true :=
  Tree.checkToFrom_split_eq box27136_11_gram51_run box27136_11_gram51_left_eq box27136_11_gram51_right_eq box27136_11_gram52_checked box27136_11_gram53_checked

def box27136_11_gram43 : Tree 12 := .split 4 0x6072a04182737043 4 7 (-61242179881813) box27136_11_gram44 box27136_11_gram51
private theorem box27136_11_gram43_checked : box27136_11_gram43.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram39_right = true :=
  Tree.checkToFrom_split_eq box27136_11_gram43_run box27136_11_gram43_left_eq box27136_11_gram43_right_eq box27136_11_gram44_checked box27136_11_gram51_checked

def box27136_11_gram39 : Tree 12 := .split 3 0x71a4a194a974 3 7 (130084915540918) box27136_11_gram40 box27136_11_gram43
private theorem box27136_11_gram39_checked : box27136_11_gram39.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram31_right = true :=
  Tree.checkToFrom_split_eq box27136_11_gram39_run box27136_11_gram39_left_eq box27136_11_gram39_right_eq box27136_11_gram40_checked box27136_11_gram43_checked

def box27136_11_gram31 : Tree 12 := .split 0 0x0 4 7 (-68391421777156) box27136_11_gram32 box27136_11_gram39
private theorem box27136_11_gram31_checked : box27136_11_gram31.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram30_left = true :=
  Tree.checkToFrom_split_eq box27136_11_gram31_run box27136_11_gram31_left_eq box27136_11_gram31_right_eq box27136_11_gram32_checked box27136_11_gram39_checked

private def box27136_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram30_right.bind (run row27136Orientation.signs 19 0x9781219092769043769260729271219021807130639493749174907484738273807371437043))).map Grid.toRows)
private def box27136_11_gram56_run0 : Option (Grid 12) := box27136_11_gram56_run0Rows.map Grid.ofRows
private theorem box27136_11_gram56_run0_eq : (box27136_11_gram30_right.bind (run row27136Orientation.signs 19 0x9781219092769043769260729271219021807130639493749174907484738273807371437043)) = box27136_11_gram56_run0 := by decide +kernel

private theorem box27136_11_gram56_run : box27136_11_gram30_right.bind (run row27136Orientation.signs 19 0x9781219092769043769260729271219021807130639493749174907484738273807371437043) = box27136_11_gram56_run0 :=
  box27136_11_gram56_run0_eq

private def box27136_11_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram56_run0 0 0 4 7 (-68391421777156) false).map Grid.toRows)
private def box27136_11_gram56_left : Option (Grid 12) := box27136_11_gram56_leftRows.map Grid.ofRows
private theorem box27136_11_gram56_left_eq : splitChild? row27136Orientation.signs box27136_11_gram56_run0 0 0 4 7 (-68391421777156) false = box27136_11_gram56_left := by decide +kernel

private def box27136_11_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram56_run0 0 0 4 7 (-68391421777156) true).map Grid.toRows)
private def box27136_11_gram56_right : Option (Grid 12) := box27136_11_gram56_rightRows.map Grid.ofRows
private theorem box27136_11_gram56_right_eq : splitChild? row27136Orientation.signs box27136_11_gram56_run0 0 0 4 7 (-68391421777156) true = box27136_11_gram56_right := by decide +kernel

private def box27136_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram56_left.bind (run row27136Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27136_11_gram57_run0 : Option (Grid 12) := box27136_11_gram57_run0Rows.map Grid.ofRows
private theorem box27136_11_gram57_run0_eq : (box27136_11_gram56_left.bind (run row27136Orientation.signs 1 0x7043)) = box27136_11_gram57_run0 := by decide +kernel

private theorem box27136_11_gram57_run : box27136_11_gram56_left.bind (run row27136Orientation.signs 1 0x7043) = box27136_11_gram57_run0 :=
  box27136_11_gram57_run0_eq

def box27136_11_gram57 : Tree 12 := .close 1 0x7043
private theorem box27136_11_gram57_checked : box27136_11_gram57.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram56_left = true :=
  Tree.checkToFrom_close_eq box27136_11_gram57_run (by decide +kernel)

private def box27136_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram56_right.bind (run row27136Orientation.signs 32 0x706276a960a9a697a974906297819271a69076206094814360728491978164a0a69060a9a6976497a974a074a6b3ba538143769260728491978192712190637063a9a6979276a094a974a374917471437692978192717140))).map Grid.toRows)
private def box27136_11_gram58_run0 : Option (Grid 12) := box27136_11_gram58_run0Rows.map Grid.ofRows
private theorem box27136_11_gram58_run0_eq : (box27136_11_gram56_right.bind (run row27136Orientation.signs 32 0x706276a960a9a697a974906297819271a69076206094814360728491978164a0a69060a9a6976497a974a074a6b3ba538143769260728491978192712190637063a9a6979276a094a974a374917471437692978192717140)) = box27136_11_gram58_run0 := by decide +kernel

private def box27136_11_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram58_run0.bind (run row27136Orientation.signs 12 0x706276a960a9a697a974906297819271a690762060948143))).map Grid.toRows)
private def box27136_11_gram58_run32 : Option (Grid 12) := box27136_11_gram58_run32Rows.map Grid.ofRows
private theorem box27136_11_gram58_run32_eq : (box27136_11_gram58_run0.bind (run row27136Orientation.signs 12 0x706276a960a9a697a974906297819271a690762060948143)) = box27136_11_gram58_run32 := by decide +kernel

private theorem box27136_11_gram58_run : box27136_11_gram56_right.bind (run row27136Orientation.signs 44 0x706276a960a9a697a974906297819271a69076206094814360728491978164a0a69060a9a6976497a974a074a6b3ba538143769260728491978192712190637063a9a6979276a094a974a374917471437692978192717140) = box27136_11_gram58_run32 :=
  run_from_eq row27136Orientation.signs 32 12 0x706276a960a9a697a974906297819271a69076206094814360728491978164a0a69060a9a6976497a974a074a6b3ba538143769260728491978192712190637063a9a6979276a094a974a374917471437692978192717140 box27136_11_gram58_run0_eq (box27136_11_gram58_run32_eq)

def box27136_11_gram58 : Tree 12 := .close 44 0x706276a960a9a697a974906297819271a69076206094814360728491978164a0a69060a9a6976497a974a074a6b3ba538143769260728491978192712190637063a9a6979276a094a974a374917471437692978192717140
private theorem box27136_11_gram58_checked : box27136_11_gram58.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram56_right = true :=
  Tree.checkToFrom_close_eq box27136_11_gram58_run (by decide +kernel)

def box27136_11_gram56 : Tree 12 := .split 19 0x9781219092769043769260729271219021807130639493749174907484738273807371437043 4 7 (-68391421777156) box27136_11_gram57 box27136_11_gram58
private theorem box27136_11_gram56_checked : box27136_11_gram56.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram30_right = true :=
  Tree.checkToFrom_split_eq box27136_11_gram56_run box27136_11_gram56_left_eq box27136_11_gram56_right_eq box27136_11_gram57_checked box27136_11_gram58_checked

def box27136_11_gram30 : Tree 12 := .split 4 0x9043649771949374 3 7 (141247229609602) box27136_11_gram31 box27136_11_gram56
theorem box27136_11_gram30_checked : box27136_11_gram30.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram29_left = true :=
  Tree.checkToFrom_split_eq box27136_11_gram30_run box27136_11_gram30_left_eq box27136_11_gram30_right_eq box27136_11_gram31_checked box27136_11_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
