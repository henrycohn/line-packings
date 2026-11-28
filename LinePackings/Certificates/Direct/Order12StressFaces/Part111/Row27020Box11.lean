module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27020 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27020_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27020Pattern row27020Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box27020_11_start : Option (Grid 12) := box27020_11_startRows.map Grid.ofRows
private theorem box27020_11_start_eq : (some (angleStart row27020Pattern row27020Cuts (207851678114774, 208221114021707))) = box27020_11_start := by decide +kernel

private def box27020_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_11_start.bind (run row27020Orientation.signs 23 0x549150415021215071309154705254915410915450415021215096a75491a78182717395b195719592759154a152))).map Grid.toRows)
private def box27020_11_gram0_run0 : Option (Grid 12) := box27020_11_gram0_run0Rows.map Grid.ofRows
private theorem box27020_11_gram0_run0_eq : (box27020_11_start.bind (run row27020Orientation.signs 23 0x549150415021215071309154705254915410915450415021215096a75491a78182717395b195719592759154a152)) = box27020_11_gram0_run0 := by decide +kernel

private theorem box27020_11_gram0_run : box27020_11_start.bind (run row27020Orientation.signs 23 0x549150415021215071309154705254915410915450415021215096a75491a78182717395b195719592759154a152) = box27020_11_gram0_run0 :=
  box27020_11_gram0_run0_eq

private def box27020_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_11_gram0_run0 0 0 1 7 (-115245927181624) false).map Grid.toRows)
private def box27020_11_gram0_left : Option (Grid 12) := box27020_11_gram0_leftRows.map Grid.ofRows
private theorem box27020_11_gram0_left_eq : splitChild? row27020Orientation.signs box27020_11_gram0_run0 0 0 1 7 (-115245927181624) false = box27020_11_gram0_left := by decide +kernel

private def box27020_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_11_gram0_run0 0 0 1 7 (-115245927181624) true).map Grid.toRows)
private def box27020_11_gram0_right : Option (Grid 12) := box27020_11_gram0_rightRows.map Grid.ofRows
private theorem box27020_11_gram0_right_eq : splitChild? row27020Orientation.signs box27020_11_gram0_run0 0 0 1 7 (-115245927181624) true = box27020_11_gram0_right := by decide +kernel

private def box27020_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_11_gram0_left.bind (run row27020Orientation.signs 24 0x914391a2935293412130321092b6914391a293522130321096a792a7a28792a6b286a28621a5a175a781827132719341))).map Grid.toRows)
private def box27020_11_gram1_run0 : Option (Grid 12) := box27020_11_gram1_run0Rows.map Grid.ofRows
private theorem box27020_11_gram1_run0_eq : (box27020_11_gram0_left.bind (run row27020Orientation.signs 24 0x914391a2935293412130321092b6914391a293522130321096a792a7a28792a6b286a28621a5a175a781827132719341)) = box27020_11_gram1_run0 := by decide +kernel

private theorem box27020_11_gram1_run : box27020_11_gram0_left.bind (run row27020Orientation.signs 24 0x914391a2935293412130321092b6914391a293522130321096a792a7a28792a6b286a28621a5a175a781827132719341) = box27020_11_gram1_run0 :=
  box27020_11_gram1_run0_eq

def box27020_11_gram1 : Tree 12 := .close 24 0x914391a2935293412130321092b6914391a293522130321096a792a7a28792a6b286a28621a5a175a781827132719341
private theorem box27020_11_gram1_checked : box27020_11_gram1.checkToFrom row27020Orientation.signs (fun _ => false) box27020_11_gram0_left = true :=
  Tree.checkToFrom_close_eq box27020_11_gram1_run (by decide +kernel)

private def box27020_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_11_gram0_right.bind (run row27020Orientation.signs 3 0x749521503210))).map Grid.toRows)
private def box27020_11_gram2_run0 : Option (Grid 12) := box27020_11_gram2_run0Rows.map Grid.ofRows
private theorem box27020_11_gram2_run0_eq : (box27020_11_gram0_right.bind (run row27020Orientation.signs 3 0x749521503210)) = box27020_11_gram2_run0 := by decide +kernel

private theorem box27020_11_gram2_run : box27020_11_gram0_right.bind (run row27020Orientation.signs 3 0x749521503210) = box27020_11_gram2_run0 :=
  box27020_11_gram2_run0_eq

private def box27020_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_11_gram2_run0 0 0 3 7 (98134611637602) false).map Grid.toRows)
private def box27020_11_gram2_left : Option (Grid 12) := box27020_11_gram2_leftRows.map Grid.ofRows
private theorem box27020_11_gram2_left_eq : splitChild? row27020Orientation.signs box27020_11_gram2_run0 0 0 3 7 (98134611637602) false = box27020_11_gram2_left := by decide +kernel

private def box27020_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_11_gram2_run0 0 0 3 7 (98134611637602) true).map Grid.toRows)
private def box27020_11_gram2_right : Option (Grid 12) := box27020_11_gram2_rightRows.map Grid.ofRows
private theorem box27020_11_gram2_right_eq : splitChild? row27020Orientation.signs box27020_11_gram2_run0 0 0 3 7 (98134611637602) true = box27020_11_gram2_right := by decide +kernel

private def box27020_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_11_gram2_left.bind (run row27020Orientation.signs 1 0xb387))).map Grid.toRows)
private def box27020_11_gram3_run0 : Option (Grid 12) := box27020_11_gram3_run0Rows.map Grid.ofRows
private theorem box27020_11_gram3_run0_eq : (box27020_11_gram2_left.bind (run row27020Orientation.signs 1 0xb387)) = box27020_11_gram3_run0 := by decide +kernel

private theorem box27020_11_gram3_run : box27020_11_gram2_left.bind (run row27020Orientation.signs 1 0xb387) = box27020_11_gram3_run0 :=
  box27020_11_gram3_run0_eq

private def box27020_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_11_gram3_run0 0 0 1 7 (-73841046539772) false).map Grid.toRows)
private def box27020_11_gram3_left : Option (Grid 12) := box27020_11_gram3_leftRows.map Grid.ofRows
private theorem box27020_11_gram3_left_eq : splitChild? row27020Orientation.signs box27020_11_gram3_run0 0 0 1 7 (-73841046539772) false = box27020_11_gram3_left := by decide +kernel

private def box27020_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_11_gram3_run0 0 0 1 7 (-73841046539772) true).map Grid.toRows)
private def box27020_11_gram3_right : Option (Grid 12) := box27020_11_gram3_rightRows.map Grid.ofRows
private theorem box27020_11_gram3_right_eq : splitChild? row27020Orientation.signs box27020_11_gram3_run0 0 0 1 7 (-73841046539772) true = box27020_11_gram3_right := by decide +kernel

private def box27020_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_11_gram3_left.bind (run row27020Orientation.signs 5 0x96a7b187a78182717451))).map Grid.toRows)
private def box27020_11_gram4_run0 : Option (Grid 12) := box27020_11_gram4_run0Rows.map Grid.ofRows
private theorem box27020_11_gram4_run0_eq : (box27020_11_gram3_left.bind (run row27020Orientation.signs 5 0x96a7b187a78182717451)) = box27020_11_gram4_run0 := by decide +kernel

private theorem box27020_11_gram4_run : box27020_11_gram3_left.bind (run row27020Orientation.signs 5 0x96a7b187a78182717451) = box27020_11_gram4_run0 :=
  box27020_11_gram4_run0_eq

private def box27020_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_11_gram4_run0 0 0 3 7 (61815291021350) false).map Grid.toRows)
private def box27020_11_gram4_left : Option (Grid 12) := box27020_11_gram4_leftRows.map Grid.ofRows
private theorem box27020_11_gram4_left_eq : splitChild? row27020Orientation.signs box27020_11_gram4_run0 0 0 3 7 (61815291021350) false = box27020_11_gram4_left := by decide +kernel

private def box27020_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_11_gram4_run0 0 0 3 7 (61815291021350) true).map Grid.toRows)
private def box27020_11_gram4_right : Option (Grid 12) := box27020_11_gram4_rightRows.map Grid.ofRows
private theorem box27020_11_gram4_right_eq : splitChild? row27020Orientation.signs box27020_11_gram4_run0 0 0 3 7 (61815291021350) true = box27020_11_gram4_right := by decide +kernel

private def box27020_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_11_gram4_left.bind (run row27020Orientation.signs 1 0xb387))).map Grid.toRows)
private def box27020_11_gram5_run0 : Option (Grid 12) := box27020_11_gram5_run0Rows.map Grid.ofRows
private theorem box27020_11_gram5_run0_eq : (box27020_11_gram4_left.bind (run row27020Orientation.signs 1 0xb387)) = box27020_11_gram5_run0 := by decide +kernel

private theorem box27020_11_gram5_run : box27020_11_gram4_left.bind (run row27020Orientation.signs 1 0xb387) = box27020_11_gram5_run0 :=
  box27020_11_gram5_run0_eq

private def box27020_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_11_gram5_run0 0 0 1 7 (-94543486860698) false).map Grid.toRows)
private def box27020_11_gram5_left : Option (Grid 12) := box27020_11_gram5_leftRows.map Grid.ofRows
private theorem box27020_11_gram5_left_eq : splitChild? row27020Orientation.signs box27020_11_gram5_run0 0 0 1 7 (-94543486860698) false = box27020_11_gram5_left := by decide +kernel

private def box27020_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_11_gram5_run0 0 0 1 7 (-94543486860698) true).map Grid.toRows)
private def box27020_11_gram5_right : Option (Grid 12) := box27020_11_gram5_rightRows.map Grid.ofRows
private theorem box27020_11_gram5_right_eq : splitChild? row27020Orientation.signs box27020_11_gram5_run0 0 0 1 7 (-94543486860698) true = box27020_11_gram5_right := by decide +kernel

private def box27020_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_11_gram5_left.bind (run row27020Orientation.signs 32 0xb37273212130321032b7b394b453b3729352549193412130321032b792b6b394b453b2539143b372935293412130321032b792b6b39491749753b453b25393522150321092b6b394b453b253934150412150b597b3949174975393525491b4719341504192b6b175917496a7b597b187b2869753a7815471537182717431))).map Grid.toRows)
private def box27020_11_gram6_run0 : Option (Grid 12) := box27020_11_gram6_run0Rows.map Grid.ofRows
private theorem box27020_11_gram6_run0_eq : (box27020_11_gram5_left.bind (run row27020Orientation.signs 32 0xb37273212130321032b7b394b453b3729352549193412130321032b792b6b394b453b2539143b372935293412130321032b792b6b39491749753b453b25393522150321092b6b394b453b253934150412150b597b3949174975393525491b4719341504192b6b175917496a7b597b187b2869753a7815471537182717431)) = box27020_11_gram6_run0 := by decide +kernel

private def box27020_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_11_gram6_run0.bind (run row27020Orientation.signs 31 0xb37273212130321032b7b394b453b3729352549193412130321032b792b6b394b453b2539143b372935293412130321032b792b6b39491749753b453b253))).map Grid.toRows)
private def box27020_11_gram6_run32 : Option (Grid 12) := box27020_11_gram6_run32Rows.map Grid.ofRows
private theorem box27020_11_gram6_run32_eq : (box27020_11_gram6_run0.bind (run row27020Orientation.signs 31 0xb37273212130321032b7b394b453b3729352549193412130321032b792b6b394b453b2539143b372935293412130321032b792b6b39491749753b453b253)) = box27020_11_gram6_run32 := by decide +kernel

private theorem box27020_11_gram6_run : box27020_11_gram5_left.bind (run row27020Orientation.signs 63 0xb37273212130321032b7b394b453b3729352549193412130321032b792b6b394b453b2539143b372935293412130321032b792b6b39491749753b453b25393522150321092b6b394b453b253934150412150b597b3949174975393525491b4719341504192b6b175917496a7b597b187b2869753a7815471537182717431) = box27020_11_gram6_run32 :=
  run_from_eq row27020Orientation.signs 32 31 0xb37273212130321032b7b394b453b3729352549193412130321032b792b6b394b453b2539143b372935293412130321032b792b6b39491749753b453b25393522150321092b6b394b453b253934150412150b597b3949174975393525491b4719341504192b6b175917496a7b597b187b2869753a7815471537182717431 box27020_11_gram6_run0_eq (box27020_11_gram6_run32_eq)

def box27020_11_gram6 : Tree 12 := .close 63 0xb37273212130321032b7b394b453b3729352549193412130321032b792b6b394b453b2539143b372935293412130321032b792b6b39491749753b453b25393522150321092b6b394b453b253934150412150b597b3949174975393525491b4719341504192b6b175917496a7b597b187b2869753a7815471537182717431
private theorem box27020_11_gram6_checked : box27020_11_gram6.checkToFrom row27020Orientation.signs (fun _ => false) box27020_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box27020_11_gram6_run (by decide +kernel)

private def box27020_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_11_gram5_right.bind (run row27020Orientation.signs 32 0xb0727042b2917451b05170515041423154b0b450b540b130213092b742b7b59732b54295b394b1749174b054b453b2539253b072b3525491b281b471b37193719751b05197419341534150413270b597b1749174b471547197517451974174317031))).map Grid.toRows)
private def box27020_11_gram7_run0 : Option (Grid 12) := box27020_11_gram7_run0Rows.map Grid.ofRows
private theorem box27020_11_gram7_run0_eq : (box27020_11_gram5_right.bind (run row27020Orientation.signs 32 0xb0727042b2917451b05170515041423154b0b450b540b130213092b742b7b59732b54295b394b1749174b054b453b2539253b072b3525491b281b471b37193719751b05197419341534150413270b597b1749174b471547197517451974174317031)) = box27020_11_gram7_run0 := by decide +kernel

private def box27020_11_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_11_gram7_run0.bind (run row27020Orientation.signs 17 0xb0727042b2917451b05170515041423154b0b450b540b130213092b742b7b59732b5))).map Grid.toRows)
private def box27020_11_gram7_run32 : Option (Grid 12) := box27020_11_gram7_run32Rows.map Grid.ofRows
private theorem box27020_11_gram7_run32_eq : (box27020_11_gram7_run0.bind (run row27020Orientation.signs 17 0xb0727042b2917451b05170515041423154b0b450b540b130213092b742b7b59732b5)) = box27020_11_gram7_run32 := by decide +kernel

private theorem box27020_11_gram7_run : box27020_11_gram5_right.bind (run row27020Orientation.signs 49 0xb0727042b2917451b05170515041423154b0b450b540b130213092b742b7b59732b54295b394b1749174b054b453b2539253b072b3525491b281b471b37193719751b05197419341534150413270b597b1749174b471547197517451974174317031) = box27020_11_gram7_run32 :=
  run_from_eq row27020Orientation.signs 32 17 0xb0727042b2917451b05170515041423154b0b450b540b130213092b742b7b59732b54295b394b1749174b054b453b2539253b072b3525491b281b471b37193719751b05197419341534150413270b597b1749174b471547197517451974174317031 box27020_11_gram7_run0_eq (box27020_11_gram7_run32_eq)

def box27020_11_gram7 : Tree 12 := .close 49 0xb0727042b2917451b05170515041423154b0b450b540b130213092b742b7b59732b54295b394b1749174b054b453b2539253b072b3525491b281b471b37193719751b05197419341534150413270b597b1749174b471547197517451974174317031
private theorem box27020_11_gram7_checked : box27020_11_gram7.checkToFrom row27020Orientation.signs (fun _ => false) box27020_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box27020_11_gram7_run (by decide +kernel)

def box27020_11_gram5 : Tree 12 := .split 1 0xb387 1 7 (-94543486860698) box27020_11_gram6 box27020_11_gram7
private theorem box27020_11_gram5_checked : box27020_11_gram5.checkToFrom row27020Orientation.signs (fun _ => false) box27020_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box27020_11_gram5_run box27020_11_gram5_left_eq box27020_11_gram5_right_eq box27020_11_gram6_checked box27020_11_gram7_checked

private def box27020_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_11_gram4_right.bind (run row27020Orientation.signs 2 0xb5979753))).map Grid.toRows)
private def box27020_11_gram8_run0 : Option (Grid 12) := box27020_11_gram8_run0Rows.map Grid.ofRows
private theorem box27020_11_gram8_run0_eq : (box27020_11_gram4_right.bind (run row27020Orientation.signs 2 0xb5979753)) = box27020_11_gram8_run0 := by decide +kernel

private theorem box27020_11_gram8_run : box27020_11_gram4_right.bind (run row27020Orientation.signs 2 0xb5979753) = box27020_11_gram8_run0 :=
  box27020_11_gram8_run0_eq

private def box27020_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_11_gram8_run0 0 0 1 7 (-94543486860698) false).map Grid.toRows)
private def box27020_11_gram8_left : Option (Grid 12) := box27020_11_gram8_leftRows.map Grid.ofRows
private theorem box27020_11_gram8_left_eq : splitChild? row27020Orientation.signs box27020_11_gram8_run0 0 0 1 7 (-94543486860698) false = box27020_11_gram8_left := by decide +kernel

private def box27020_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_11_gram8_run0 0 0 1 7 (-94543486860698) true).map Grid.toRows)
private def box27020_11_gram8_right : Option (Grid 12) := box27020_11_gram8_rightRows.map Grid.ofRows
private theorem box27020_11_gram8_right_eq : splitChild? row27020Orientation.signs box27020_11_gram8_run0 0 0 1 7 (-94543486860698) true = box27020_11_gram8_right := by decide +kernel

private def box27020_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_11_gram8_left.bind (run row27020Orientation.signs 32 0x973292719341213032b7b3949753b453b25392539143b35293529341321092b6b394b253914393529341534121305410321092b6b4959154b2535041502121305410321096a7b3752173a7815471327174517431))).map Grid.toRows)
private def box27020_11_gram9_run0 : Option (Grid 12) := box27020_11_gram9_run0Rows.map Grid.ofRows
private theorem box27020_11_gram9_run0_eq : (box27020_11_gram8_left.bind (run row27020Orientation.signs 32 0x973292719341213032b7b3949753b453b25392539143b35293529341321092b6b394b253914393529341534121305410321092b6b4959154b2535041502121305410321096a7b3752173a7815471327174517431)) = box27020_11_gram9_run0 := by decide +kernel

private def box27020_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_11_gram9_run0.bind (run row27020Orientation.signs 10 0x973292719341213032b7b3949753b453b2539253))).map Grid.toRows)
private def box27020_11_gram9_run32 : Option (Grid 12) := box27020_11_gram9_run32Rows.map Grid.ofRows
private theorem box27020_11_gram9_run32_eq : (box27020_11_gram9_run0.bind (run row27020Orientation.signs 10 0x973292719341213032b7b3949753b453b2539253)) = box27020_11_gram9_run32 := by decide +kernel

private theorem box27020_11_gram9_run : box27020_11_gram8_left.bind (run row27020Orientation.signs 42 0x973292719341213032b7b3949753b453b25392539143b35293529341321092b6b394b253914393529341534121305410321092b6b4959154b2535041502121305410321096a7b3752173a7815471327174517431) = box27020_11_gram9_run32 :=
  run_from_eq row27020Orientation.signs 32 10 0x973292719341213032b7b3949753b453b25392539143b35293529341321092b6b394b253914393529341534121305410321092b6b4959154b2535041502121305410321096a7b3752173a7815471327174517431 box27020_11_gram9_run0_eq (box27020_11_gram9_run32_eq)

def box27020_11_gram9 : Tree 12 := .close 42 0x973292719341213032b7b3949753b453b25392539143b35293529341321092b6b394b253914393529341534121305410321092b6b4959154b2535041502121305410321096a7b3752173a7815471327174517431
private theorem box27020_11_gram9_checked : box27020_11_gram9.checkToFrom row27020Orientation.signs (fun _ => false) box27020_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box27020_11_gram9_run (by decide +kernel)

private def box27020_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_11_gram8_right.bind (run row27020Orientation.signs 3 0xb175b253b375))).map Grid.toRows)
private def box27020_11_gram10_run0 : Option (Grid 12) := box27020_11_gram10_run0Rows.map Grid.ofRows
private theorem box27020_11_gram10_run0_eq : (box27020_11_gram8_right.bind (run row27020Orientation.signs 3 0xb175b253b375)) = box27020_11_gram10_run0 := by decide +kernel

private theorem box27020_11_gram10_run : box27020_11_gram8_right.bind (run row27020Orientation.signs 3 0xb175b253b375) = box27020_11_gram10_run0 :=
  box27020_11_gram10_run0_eq

private def box27020_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_11_gram10_run0 0 0 3 7 (79974951329476) false).map Grid.toRows)
private def box27020_11_gram10_left : Option (Grid 12) := box27020_11_gram10_leftRows.map Grid.ofRows
private theorem box27020_11_gram10_left_eq : splitChild? row27020Orientation.signs box27020_11_gram10_run0 0 0 3 7 (79974951329476) false = box27020_11_gram10_left := by decide +kernel

private def box27020_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_11_gram10_run0 0 0 3 7 (79974951329476) true).map Grid.toRows)
private def box27020_11_gram10_right : Option (Grid 12) := box27020_11_gram10_rightRows.map Grid.ofRows
private theorem box27020_11_gram10_right_eq : splitChild? row27020Orientation.signs box27020_11_gram10_run0 0 0 3 7 (79974951329476) true = box27020_11_gram10_right := by decide +kernel

private def box27020_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_11_gram10_left.bind (run row27020Orientation.signs 32 0x312032b721b7b394b174b453b253937297b19341b540b13092b63295b394b1749174b054b5739753b453b2539253b072b35293525491b0519341b450b38792b6b375b1749174b253b07254715371b05174317031))).map Grid.toRows)
private def box27020_11_gram11_run0 : Option (Grid 12) := box27020_11_gram11_run0Rows.map Grid.ofRows
private theorem box27020_11_gram11_run0_eq : (box27020_11_gram10_left.bind (run row27020Orientation.signs 32 0x312032b721b7b394b174b453b253937297b19341b540b13092b63295b394b1749174b054b5739753b453b2539253b072b35293525491b0519341b450b38792b6b375b1749174b253b07254715371b05174317031)) = box27020_11_gram11_run0 := by decide +kernel

private def box27020_11_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_11_gram11_run0.bind (run row27020Orientation.signs 10 0x312032b721b7b394b174b453b253937297b19341))).map Grid.toRows)
private def box27020_11_gram11_run32 : Option (Grid 12) := box27020_11_gram11_run32Rows.map Grid.ofRows
private theorem box27020_11_gram11_run32_eq : (box27020_11_gram11_run0.bind (run row27020Orientation.signs 10 0x312032b721b7b394b174b453b253937297b19341)) = box27020_11_gram11_run32 := by decide +kernel

private theorem box27020_11_gram11_run : box27020_11_gram10_left.bind (run row27020Orientation.signs 42 0x312032b721b7b394b174b453b253937297b19341b540b13092b63295b394b1749174b054b5739753b453b2539253b072b35293525491b0519341b450b38792b6b375b1749174b253b07254715371b05174317031) = box27020_11_gram11_run32 :=
  run_from_eq row27020Orientation.signs 32 10 0x312032b721b7b394b174b453b253937297b19341b540b13092b63295b394b1749174b054b5739753b453b2539253b072b35293525491b0519341b450b38792b6b375b1749174b253b07254715371b05174317031 box27020_11_gram11_run0_eq (box27020_11_gram11_run32_eq)

def box27020_11_gram11 : Tree 12 := .close 42 0x312032b721b7b394b174b453b253937297b19341b540b13092b63295b394b1749174b054b5739753b453b2539253b072b35293525491b0519341b450b38792b6b375b1749174b253b07254715371b05174317031
private theorem box27020_11_gram11_checked : box27020_11_gram11.checkToFrom row27020Orientation.signs (fun _ => false) box27020_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box27020_11_gram11_run (by decide +kernel)

private def box27020_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_11_gram10_right.bind (run row27020Orientation.signs 32 0x91439372917293419721213032b792b696b5b3949174b5739753b4539253b35293525491b281934121303210b59792b6b1759174b5739753b352b281b450213082738173b372b0723271b05174317031))).map Grid.toRows)
private def box27020_11_gram12_run0 : Option (Grid 12) := box27020_11_gram12_run0Rows.map Grid.ofRows
private theorem box27020_11_gram12_run0_eq : (box27020_11_gram10_right.bind (run row27020Orientation.signs 32 0x91439372917293419721213032b792b696b5b3949174b5739753b4539253b35293525491b281934121303210b59792b6b1759174b5739753b352b281b450213082738173b372b0723271b05174317031)) = box27020_11_gram12_run0 := by decide +kernel

private def box27020_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_11_gram12_run0.bind (run row27020Orientation.signs 8 0x91439372917293419721213032b792b6))).map Grid.toRows)
private def box27020_11_gram12_run32 : Option (Grid 12) := box27020_11_gram12_run32Rows.map Grid.ofRows
private theorem box27020_11_gram12_run32_eq : (box27020_11_gram12_run0.bind (run row27020Orientation.signs 8 0x91439372917293419721213032b792b6)) = box27020_11_gram12_run32 := by decide +kernel

private theorem box27020_11_gram12_run : box27020_11_gram10_right.bind (run row27020Orientation.signs 40 0x91439372917293419721213032b792b696b5b3949174b5739753b4539253b35293525491b281934121303210b59792b6b1759174b5739753b352b281b450213082738173b372b0723271b05174317031) = box27020_11_gram12_run32 :=
  run_from_eq row27020Orientation.signs 32 8 0x91439372917293419721213032b792b696b5b3949174b5739753b4539253b35293525491b281934121303210b59792b6b1759174b5739753b352b281b450213082738173b372b0723271b05174317031 box27020_11_gram12_run0_eq (box27020_11_gram12_run32_eq)

def box27020_11_gram12 : Tree 12 := .close 40 0x91439372917293419721213032b792b696b5b3949174b5739753b4539253b35293525491b281934121303210b59792b6b1759174b5739753b352b281b450213082738173b372b0723271b05174317031
private theorem box27020_11_gram12_checked : box27020_11_gram12.checkToFrom row27020Orientation.signs (fun _ => false) box27020_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box27020_11_gram12_run (by decide +kernel)

def box27020_11_gram10 : Tree 12 := .split 3 0xb175b253b375 3 7 (79974951329476) box27020_11_gram11 box27020_11_gram12
private theorem box27020_11_gram10_checked : box27020_11_gram10.checkToFrom row27020Orientation.signs (fun _ => false) box27020_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box27020_11_gram10_run box27020_11_gram10_left_eq box27020_11_gram10_right_eq box27020_11_gram11_checked box27020_11_gram12_checked

def box27020_11_gram8 : Tree 12 := .split 2 0xb5979753 1 7 (-94543486860698) box27020_11_gram9 box27020_11_gram10
private theorem box27020_11_gram8_checked : box27020_11_gram8.checkToFrom row27020Orientation.signs (fun _ => false) box27020_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box27020_11_gram8_run box27020_11_gram8_left_eq box27020_11_gram8_right_eq box27020_11_gram9_checked box27020_11_gram10_checked

def box27020_11_gram4 : Tree 12 := .split 5 0x96a7b187a78182717451 3 7 (61815291021350) box27020_11_gram5 box27020_11_gram8
private theorem box27020_11_gram4_checked : box27020_11_gram4.checkToFrom row27020Orientation.signs (fun _ => false) box27020_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box27020_11_gram4_run box27020_11_gram4_left_eq box27020_11_gram4_right_eq box27020_11_gram5_checked box27020_11_gram8_checked

private def box27020_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_11_gram3_right.bind (run row27020Orientation.signs 32 0x42b992b7b2949231423197212130321021b7b175b19491743254b45392534253b35274519341423121304210321042b7b59732959174b37254919751934192b69174b253975174515341b597b39491745491937197519341b49591745471975174517431))).map Grid.toRows)
private def box27020_11_gram13_run0 : Option (Grid 12) := box27020_11_gram13_run0Rows.map Grid.ofRows
private theorem box27020_11_gram13_run0_eq : (box27020_11_gram3_right.bind (run row27020Orientation.signs 32 0x42b992b7b2949231423197212130321021b7b175b19491743254b45392534253b35274519341423121304210321042b7b59732959174b37254919751934192b69174b253975174515341b597b39491745491937197519341b49591745471975174517431)) = box27020_11_gram13_run0 := by decide +kernel

private def box27020_11_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_11_gram13_run0.bind (run row27020Orientation.signs 18 0x42b992b7b2949231423197212130321021b7b175b19491743254b45392534253b3527451))).map Grid.toRows)
private def box27020_11_gram13_run32 : Option (Grid 12) := box27020_11_gram13_run32Rows.map Grid.ofRows
private theorem box27020_11_gram13_run32_eq : (box27020_11_gram13_run0.bind (run row27020Orientation.signs 18 0x42b992b7b2949231423197212130321021b7b175b19491743254b45392534253b3527451)) = box27020_11_gram13_run32 := by decide +kernel

private theorem box27020_11_gram13_run : box27020_11_gram3_right.bind (run row27020Orientation.signs 50 0x42b992b7b2949231423197212130321021b7b175b19491743254b45392534253b35274519341423121304210321042b7b59732959174b37254919751934192b69174b253975174515341b597b39491745491937197519341b49591745471975174517431) = box27020_11_gram13_run32 :=
  run_from_eq row27020Orientation.signs 32 18 0x42b992b7b2949231423197212130321021b7b175b19491743254b45392534253b35274519341423121304210321042b7b59732959174b37254919751934192b69174b253975174515341b597b39491745491937197519341b49591745471975174517431 box27020_11_gram13_run0_eq (box27020_11_gram13_run32_eq)

def box27020_11_gram13 : Tree 12 := .close 50 0x42b992b7b2949231423197212130321021b7b175b19491743254b45392534253b35274519341423121304210321042b7b59732959174b37254919751934192b69174b253975174515341b597b39491745491937197519341b49591745471975174517431
private theorem box27020_11_gram13_checked : box27020_11_gram13.checkToFrom row27020Orientation.signs (fun _ => false) box27020_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box27020_11_gram13_run (by decide +kernel)

def box27020_11_gram3 : Tree 12 := .split 1 0xb387 1 7 (-73841046539772) box27020_11_gram4 box27020_11_gram13
private theorem box27020_11_gram3_checked : box27020_11_gram3.checkToFrom row27020Orientation.signs (fun _ => false) box27020_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box27020_11_gram3_run box27020_11_gram3_left_eq box27020_11_gram3_right_eq box27020_11_gram4_checked box27020_11_gram13_checked

private def box27020_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_11_gram2_right.bind (run row27020Orientation.signs 5 0xb37596a7b5979375a753))).map Grid.toRows)
private def box27020_11_gram14_run0 : Option (Grid 12) := box27020_11_gram14_run0Rows.map Grid.ofRows
private theorem box27020_11_gram14_run0_eq : (box27020_11_gram2_right.bind (run row27020Orientation.signs 5 0xb37596a7b5979375a753)) = box27020_11_gram14_run0 := by decide +kernel

private theorem box27020_11_gram14_run : box27020_11_gram2_right.bind (run row27020Orientation.signs 5 0xb37596a7b5979375a753) = box27020_11_gram14_run0 :=
  box27020_11_gram14_run0_eq

private def box27020_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_11_gram14_run0 0 0 1 7 (-73841046539772) false).map Grid.toRows)
private def box27020_11_gram14_left : Option (Grid 12) := box27020_11_gram14_leftRows.map Grid.ofRows
private theorem box27020_11_gram14_left_eq : splitChild? row27020Orientation.signs box27020_11_gram14_run0 0 0 1 7 (-73841046539772) false = box27020_11_gram14_left := by decide +kernel

private def box27020_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_11_gram14_run0 0 0 1 7 (-73841046539772) true).map Grid.toRows)
private def box27020_11_gram14_right : Option (Grid 12) := box27020_11_gram14_rightRows.map Grid.ofRows
private theorem box27020_11_gram14_right_eq : splitChild? row27020Orientation.signs box27020_11_gram14_run0 0 0 1 7 (-73841046539772) true = box27020_11_gram14_right := by decide +kernel

private def box27020_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_11_gram14_left.bind (run row27020Orientation.signs 24 0x319491729352713292712130321092b69753b2539253b3729352b281732121303210b18792a682732173a25382713271))).map Grid.toRows)
private def box27020_11_gram15_run0 : Option (Grid 12) := box27020_11_gram15_run0Rows.map Grid.ofRows
private theorem box27020_11_gram15_run0_eq : (box27020_11_gram14_left.bind (run row27020Orientation.signs 24 0x319491729352713292712130321092b69753b2539253b3729352b281732121303210b18792a682732173a25382713271)) = box27020_11_gram15_run0 := by decide +kernel

private theorem box27020_11_gram15_run : box27020_11_gram14_left.bind (run row27020Orientation.signs 24 0x319491729352713292712130321092b69753b2539253b3729352b281732121303210b18792a682732173a25382713271) = box27020_11_gram15_run0 :=
  box27020_11_gram15_run0_eq

def box27020_11_gram15 : Tree 12 := .close 24 0x319491729352713292712130321092b69753b2539253b3729352b281732121303210b18792a682732173a25382713271
private theorem box27020_11_gram15_checked : box27020_11_gram15.checkToFrom row27020Orientation.signs (fun _ => false) box27020_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box27020_11_gram15_run (by decide +kernel)

private def box27020_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_11_gram14_right.bind (run row27020Orientation.signs 11 0x2150b375b1755041b597925354919751934190419175))).map Grid.toRows)
private def box27020_11_gram16_run0 : Option (Grid 12) := box27020_11_gram16_run0Rows.map Grid.ofRows
private theorem box27020_11_gram16_run0_eq : (box27020_11_gram14_right.bind (run row27020Orientation.signs 11 0x2150b375b1755041b597925354919751934190419175)) = box27020_11_gram16_run0 := by decide +kernel

private theorem box27020_11_gram16_run : box27020_11_gram14_right.bind (run row27020Orientation.signs 11 0x2150b375b1755041b597925354919751934190419175) = box27020_11_gram16_run0 :=
  box27020_11_gram16_run0_eq

private def box27020_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_11_gram16_run0 0 0 3 7 (134453932253854) false).map Grid.toRows)
private def box27020_11_gram16_left : Option (Grid 12) := box27020_11_gram16_leftRows.map Grid.ofRows
private theorem box27020_11_gram16_left_eq : splitChild? row27020Orientation.signs box27020_11_gram16_run0 0 0 3 7 (134453932253854) false = box27020_11_gram16_left := by decide +kernel

private def box27020_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_11_gram16_run0 0 0 3 7 (134453932253854) true).map Grid.toRows)
private def box27020_11_gram16_right : Option (Grid 12) := box27020_11_gram16_rightRows.map Grid.ofRows
private theorem box27020_11_gram16_right_eq : splitChild? row27020Orientation.signs box27020_11_gram16_run0 0 0 3 7 (134453932253854) true = box27020_11_gram16_right := by decide +kernel

private def box27020_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_11_gram16_left.bind (run row27020Orientation.signs 26 0xb094b453b0539043b3729372b072907270329271b0519031972193212130321021b732959753b182935292b6b253b372b2818273))).map Grid.toRows)
private def box27020_11_gram17_run0 : Option (Grid 12) := box27020_11_gram17_run0Rows.map Grid.ofRows
private theorem box27020_11_gram17_run0_eq : (box27020_11_gram16_left.bind (run row27020Orientation.signs 26 0xb094b453b0539043b3729372b072907270329271b0519031972193212130321021b732959753b182935292b6b253b372b2818273)) = box27020_11_gram17_run0 := by decide +kernel

private theorem box27020_11_gram17_run : box27020_11_gram16_left.bind (run row27020Orientation.signs 26 0xb094b453b0539043b3729372b072907270329271b0519031972193212130321021b732959753b182935292b6b253b372b2818273) = box27020_11_gram17_run0 :=
  box27020_11_gram17_run0_eq

def box27020_11_gram17 : Tree 12 := .close 26 0xb094b453b0539043b3729372b072907270329271b0519031972193212130321021b732959753b182935292b6b253b372b2818273
private theorem box27020_11_gram17_checked : box27020_11_gram17.checkToFrom row27020Orientation.signs (fun _ => false) box27020_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box27020_11_gram17_run (by decide +kernel)

private def box27020_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_11_gram16_right.bind (run row27020Orientation.signs 11 0x91729132927193212130321092b79375327521739753))).map Grid.toRows)
private def box27020_11_gram18_run0 : Option (Grid 12) := box27020_11_gram18_run0Rows.map Grid.ofRows
private theorem box27020_11_gram18_run0_eq : (box27020_11_gram16_right.bind (run row27020Orientation.signs 11 0x91729132927193212130321092b79375327521739753)) = box27020_11_gram18_run0 := by decide +kernel

private theorem box27020_11_gram18_run : box27020_11_gram16_right.bind (run row27020Orientation.signs 11 0x91729132927193212130321092b79375327521739753) = box27020_11_gram18_run0 :=
  box27020_11_gram18_run0_eq

def box27020_11_gram18 : Tree 12 := .close 11 0x91729132927193212130321092b79375327521739753
private theorem box27020_11_gram18_checked : box27020_11_gram18.checkToFrom row27020Orientation.signs (fun _ => false) box27020_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box27020_11_gram18_run (by decide +kernel)

def box27020_11_gram16 : Tree 12 := .split 11 0x2150b375b1755041b597925354919751934190419175 3 7 (134453932253854) box27020_11_gram17 box27020_11_gram18
private theorem box27020_11_gram16_checked : box27020_11_gram16.checkToFrom row27020Orientation.signs (fun _ => false) box27020_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box27020_11_gram16_run box27020_11_gram16_left_eq box27020_11_gram16_right_eq box27020_11_gram17_checked box27020_11_gram18_checked

def box27020_11_gram14 : Tree 12 := .split 5 0xb37596a7b5979375a753 1 7 (-73841046539772) box27020_11_gram15 box27020_11_gram16
private theorem box27020_11_gram14_checked : box27020_11_gram14.checkToFrom row27020Orientation.signs (fun _ => false) box27020_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box27020_11_gram14_run box27020_11_gram14_left_eq box27020_11_gram14_right_eq box27020_11_gram15_checked box27020_11_gram16_checked

def box27020_11_gram2 : Tree 12 := .split 3 0x749521503210 3 7 (98134611637602) box27020_11_gram3 box27020_11_gram14
private theorem box27020_11_gram2_checked : box27020_11_gram2.checkToFrom row27020Orientation.signs (fun _ => false) box27020_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27020_11_gram2_run box27020_11_gram2_left_eq box27020_11_gram2_right_eq box27020_11_gram3_checked box27020_11_gram14_checked

def box27020_11_gram0 : Tree 12 := .split 23 0x549150415021215071309154705254915410915450415021215096a75491a78182717395b195719592759154a152 1 7 (-115245927181624) box27020_11_gram1 box27020_11_gram2
private theorem box27020_11_gram0_checked : box27020_11_gram0.checkToFrom row27020Orientation.signs (fun _ => false) box27020_11_start = true :=
  Tree.checkToFrom_split_eq box27020_11_gram0_run box27020_11_gram0_left_eq box27020_11_gram0_right_eq box27020_11_gram1_checked box27020_11_gram2_checked

def box27020_11 : CoherenceTree 12 := .box box27020_11_gram0

theorem box27020_11_checked : box27020_11.withAngles row27020Pattern row27020Orientation.signs row27020Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27020Pattern) (s := row27020Orientation.signs) (cuts := row27020Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27020_11_gram0)
    box27020_11_start_eq box27020_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
