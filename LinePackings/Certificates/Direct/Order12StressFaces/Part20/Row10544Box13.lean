module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10544 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10544_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10544Pattern row10544Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box10544_13_start : Option (Grid 12) := box10544_13_startRows.map Grid.ofRows
private theorem box10544_13_start_eq : (some (angleStart row10544Pattern row10544Cuts (208590549928640, 208959985835573))) = box10544_13_start := by decide +kernel

private def box10544_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_13_start.bind (run row10544Orientation.signs 20 0x3210403121304310321040312130431032107093903140312130321085b682b6a083908343912130))).map Grid.toRows)
private def box10544_13_gram0_run0 : Option (Grid 12) := box10544_13_gram0_run0Rows.map Grid.ofRows
private theorem box10544_13_gram0_run0_eq : (box10544_13_start.bind (run row10544Orientation.signs 20 0x3210403121304310321040312130431032107093903140312130321085b682b6a083908343912130)) = box10544_13_gram0_run0 := by decide +kernel

private theorem box10544_13_gram0_run : box10544_13_start.bind (run row10544Orientation.signs 20 0x3210403121304310321040312130431032107093903140312130321085b682b6a083908343912130) = box10544_13_gram0_run0 :=
  box10544_13_gram0_run0_eq

private def box10544_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_13_gram0_run0 0 0 7 8 (114393244358484) false).map Grid.toRows)
private def box10544_13_gram0_left : Option (Grid 12) := box10544_13_gram0_leftRows.map Grid.ofRows
private theorem box10544_13_gram0_left_eq : splitChild? row10544Orientation.signs box10544_13_gram0_run0 0 0 7 8 (114393244358484) false = box10544_13_gram0_left := by decide +kernel

private def box10544_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_13_gram0_run0 0 0 7 8 (114393244358484) true).map Grid.toRows)
private def box10544_13_gram0_right : Option (Grid 12) := box10544_13_gram0_rightRows.map Grid.ofRows
private theorem box10544_13_gram0_right_eq : splitChild? row10544Orientation.signs box10544_13_gram0_run0 0 0 7 8 (114393244358484) true = box10544_13_gram0_right := by decide +kernel

private def box10544_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_13_gram0_left.bind (run row10544Orientation.signs 12 0x6498431086b9814340314310403143104031431040314310))).map Grid.toRows)
private def box10544_13_gram1_run0 : Option (Grid 12) := box10544_13_gram1_run0Rows.map Grid.ofRows
private theorem box10544_13_gram1_run0_eq : (box10544_13_gram0_left.bind (run row10544Orientation.signs 12 0x6498431086b9814340314310403143104031431040314310)) = box10544_13_gram1_run0 := by decide +kernel

private theorem box10544_13_gram1_run : box10544_13_gram0_left.bind (run row10544Orientation.signs 12 0x6498431086b9814340314310403143104031431040314310) = box10544_13_gram1_run0 :=
  box10544_13_gram1_run0_eq

private def box10544_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_13_gram1_run0 0 0 4 7 (-98338764014134) false).map Grid.toRows)
private def box10544_13_gram1_left : Option (Grid 12) := box10544_13_gram1_leftRows.map Grid.ofRows
private theorem box10544_13_gram1_left_eq : splitChild? row10544Orientation.signs box10544_13_gram1_run0 0 0 4 7 (-98338764014134) false = box10544_13_gram1_left := by decide +kernel

private def box10544_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_13_gram1_run0 0 0 4 7 (-98338764014134) true).map Grid.toRows)
private def box10544_13_gram1_right : Option (Grid 12) := box10544_13_gram1_rightRows.map Grid.ofRows
private theorem box10544_13_gram1_right_eq : splitChild? row10544Orientation.signs box10544_13_gram1_run0 0 0 4 7 (-98338764014134) true = box10544_13_gram1_right := by decide +kernel

private def box10544_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_13_gram1_left.bind (run row10544Orientation.signs 1 0xb174))).map Grid.toRows)
private def box10544_13_gram2_run0 : Option (Grid 12) := box10544_13_gram2_run0Rows.map Grid.ofRows
private theorem box10544_13_gram2_run0_eq : (box10544_13_gram1_left.bind (run row10544Orientation.signs 1 0xb174)) = box10544_13_gram2_run0 := by decide +kernel

private theorem box10544_13_gram2_run : box10544_13_gram1_left.bind (run row10544Orientation.signs 1 0xb174) = box10544_13_gram2_run0 :=
  box10544_13_gram2_run0_eq

private def box10544_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_13_gram2_run0 0 0 7 8 (73038503250276) false).map Grid.toRows)
private def box10544_13_gram2_left : Option (Grid 12) := box10544_13_gram2_leftRows.map Grid.ofRows
private theorem box10544_13_gram2_left_eq : splitChild? row10544Orientation.signs box10544_13_gram2_run0 0 0 7 8 (73038503250276) false = box10544_13_gram2_left := by decide +kernel

private def box10544_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_13_gram2_run0 0 0 7 8 (73038503250276) true).map Grid.toRows)
private def box10544_13_gram2_right : Option (Grid 12) := box10544_13_gram2_rightRows.map Grid.ofRows
private theorem box10544_13_gram2_right_eq : splitChild? row10544Orientation.signs box10544_13_gram2_run0 0 0 7 8 (73038503250276) true = box10544_13_gram2_right := by decide +kernel

private def box10544_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_13_gram2_left.bind (run row10544Orientation.signs 32 0x708660b4869464b161b0b4806498b6876187608761b470b460b4869487b3b183b073b04340b1439164b0b4806498b387438786949184817487b3b183b07374b140b164b0b480b38787b36193b183b073b38770838173))).map Grid.toRows)
private def box10544_13_gram3_run0 : Option (Grid 12) := box10544_13_gram3_run0Rows.map Grid.ofRows
private theorem box10544_13_gram3_run0_eq : (box10544_13_gram2_left.bind (run row10544Orientation.signs 32 0x708660b4869464b161b0b4806498b6876187608761b470b460b4869487b3b183b073b04340b1439164b0b4806498b387438786949184817487b3b183b07374b140b164b0b480b38787b36193b183b073b38770838173)) = box10544_13_gram3_run0 := by decide +kernel

private def box10544_13_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_13_gram3_run0.bind (run row10544Orientation.signs 11 0x708660b4869464b161b0b4806498b6876187608761b4))).map Grid.toRows)
private def box10544_13_gram3_run32 : Option (Grid 12) := box10544_13_gram3_run32Rows.map Grid.ofRows
private theorem box10544_13_gram3_run32_eq : (box10544_13_gram3_run0.bind (run row10544Orientation.signs 11 0x708660b4869464b161b0b4806498b6876187608761b4)) = box10544_13_gram3_run32 := by decide +kernel

private theorem box10544_13_gram3_run : box10544_13_gram2_left.bind (run row10544Orientation.signs 43 0x708660b4869464b161b0b4806498b6876187608761b470b460b4869487b3b183b073b04340b1439164b0b4806498b387438786949184817487b3b183b07374b140b164b0b480b38787b36193b183b073b38770838173) = box10544_13_gram3_run32 :=
  run_from_eq row10544Orientation.signs 32 11 0x708660b4869464b161b0b4806498b6876187608761b470b460b4869487b3b183b073b04340b1439164b0b4806498b387438786949184817487b3b183b07374b140b164b0b480b38787b36193b183b073b38770838173 box10544_13_gram3_run0_eq (box10544_13_gram3_run32_eq)

def box10544_13_gram3 : Tree 12 := .close 43 0x708660b4869464b161b0b4806498b6876187608761b470b460b4869487b3b183b073b04340b1439164b0b4806498b387438786949184817487b3b183b07374b140b164b0b480b38787b36193b183b073b38770838173
private theorem box10544_13_gram3_checked : box10544_13_gram3.checkToFrom row10544Orientation.signs (fun _ => false) box10544_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box10544_13_gram3_run (by decide +kernel)

private def box10544_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_13_gram2_right.bind (run row10544Orientation.signs 32 0x64988694978440314310649886944031431064988694649886946498869464987486869464988694649886946498869464988694403164988694718343919031a687648791848174))).map Grid.toRows)
private def box10544_13_gram4_run0 : Option (Grid 12) := box10544_13_gram4_run0Rows.map Grid.ofRows
private theorem box10544_13_gram4_run0_eq : (box10544_13_gram2_right.bind (run row10544Orientation.signs 32 0x64988694978440314310649886944031431064988694649886946498869464987486869464988694649886946498869464988694403164988694718343919031a687648791848174)) = box10544_13_gram4_run0 := by decide +kernel

private def box10544_13_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_13_gram4_run0.bind (run row10544Orientation.signs 4 0x6498869497844031))).map Grid.toRows)
private def box10544_13_gram4_run32 : Option (Grid 12) := box10544_13_gram4_run32Rows.map Grid.ofRows
private theorem box10544_13_gram4_run32_eq : (box10544_13_gram4_run0.bind (run row10544Orientation.signs 4 0x6498869497844031)) = box10544_13_gram4_run32 := by decide +kernel

private theorem box10544_13_gram4_run : box10544_13_gram2_right.bind (run row10544Orientation.signs 36 0x64988694978440314310649886944031431064988694649886946498869464987486869464988694649886946498869464988694403164988694718343919031a687648791848174) = box10544_13_gram4_run32 :=
  run_from_eq row10544Orientation.signs 32 4 0x64988694978440314310649886944031431064988694649886946498869464987486869464988694649886946498869464988694403164988694718343919031a687648791848174 box10544_13_gram4_run0_eq (box10544_13_gram4_run32_eq)

private def box10544_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_13_gram4_run32 0 0 4 7 (-123039918910319) false).map Grid.toRows)
private def box10544_13_gram4_left : Option (Grid 12) := box10544_13_gram4_leftRows.map Grid.ofRows
private theorem box10544_13_gram4_left_eq : splitChild? row10544Orientation.signs box10544_13_gram4_run32 0 0 4 7 (-123039918910319) false = box10544_13_gram4_left := by decide +kernel

private def box10544_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_13_gram4_run32 0 0 4 7 (-123039918910319) true).map Grid.toRows)
private def box10544_13_gram4_right : Option (Grid 12) := box10544_13_gram4_rightRows.map Grid.ofRows
private theorem box10544_13_gram4_right_eq : splitChild? row10544Orientation.signs box10544_13_gram4_run32 0 0 4 7 (-123039918910319) true = box10544_13_gram4_right := by decide +kernel

private def box10544_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_13_gram4_left.bind (run row10544Orientation.signs 1 0x8174))).map Grid.toRows)
private def box10544_13_gram5_run0 : Option (Grid 12) := box10544_13_gram5_run0Rows.map Grid.ofRows
private theorem box10544_13_gram5_run0_eq : (box10544_13_gram4_left.bind (run row10544Orientation.signs 1 0x8174)) = box10544_13_gram5_run0 := by decide +kernel

private theorem box10544_13_gram5_run : box10544_13_gram4_left.bind (run row10544Orientation.signs 1 0x8174) = box10544_13_gram5_run0 :=
  box10544_13_gram5_run0_eq

def box10544_13_gram5 : Tree 12 := .close 1 0x8174
private theorem box10544_13_gram5_checked : box10544_13_gram5.checkToFrom row10544Orientation.signs (fun _ => false) box10544_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box10544_13_gram5_run (by decide +kernel)

private def box10544_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_13_gram4_right.bind (run row10544Orientation.signs 32 0x843043104098809490629271726140312130439132409310428742969062927172618260613072a863878794869461846084976480a3403182a061304310649863a7a286a0868694a09497846084a974a67440314310))).map Grid.toRows)
private def box10544_13_gram6_run0 : Option (Grid 12) := box10544_13_gram6_run0Rows.map Grid.ofRows
private theorem box10544_13_gram6_run0_eq : (box10544_13_gram4_right.bind (run row10544Orientation.signs 32 0x843043104098809490629271726140312130439132409310428742969062927172618260613072a863878794869461846084976480a3403182a061304310649863a7a286a0868694a09497846084a974a67440314310)) = box10544_13_gram6_run0 := by decide +kernel

private def box10544_13_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_13_gram6_run0.bind (run row10544Orientation.signs 11 0x84304310409880949062927172614031213043913240))).map Grid.toRows)
private def box10544_13_gram6_run32 : Option (Grid 12) := box10544_13_gram6_run32Rows.map Grid.ofRows
private theorem box10544_13_gram6_run32_eq : (box10544_13_gram6_run0.bind (run row10544Orientation.signs 11 0x84304310409880949062927172614031213043913240)) = box10544_13_gram6_run32 := by decide +kernel

private theorem box10544_13_gram6_run : box10544_13_gram4_right.bind (run row10544Orientation.signs 43 0x843043104098809490629271726140312130439132409310428742969062927172618260613072a863878794869461846084976480a3403182a061304310649863a7a286a0868694a09497846084a974a67440314310) = box10544_13_gram6_run32 :=
  run_from_eq row10544Orientation.signs 32 11 0x843043104098809490629271726140312130439132409310428742969062927172618260613072a863878794869461846084976480a3403182a061304310649863a7a286a0868694a09497846084a974a67440314310 box10544_13_gram6_run0_eq (box10544_13_gram6_run32_eq)

def box10544_13_gram6 : Tree 12 := .close 43 0x843043104098809490629271726140312130439132409310428742969062927172618260613072a863878794869461846084976480a3403182a061304310649863a7a286a0868694a09497846084a974a67440314310
private theorem box10544_13_gram6_checked : box10544_13_gram6.checkToFrom row10544Orientation.signs (fun _ => false) box10544_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box10544_13_gram6_run (by decide +kernel)

def box10544_13_gram4 : Tree 12 := .split 36 0x64988694978440314310649886944031431064988694649886946498869464987486869464988694649886946498869464988694403164988694718343919031a687648791848174 4 7 (-123039918910319) box10544_13_gram5 box10544_13_gram6
private theorem box10544_13_gram4_checked : box10544_13_gram4.checkToFrom row10544Orientation.signs (fun _ => false) box10544_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box10544_13_gram4_run box10544_13_gram4_left_eq box10544_13_gram4_right_eq box10544_13_gram5_checked box10544_13_gram6_checked

def box10544_13_gram2 : Tree 12 := .split 1 0xb174 7 8 (73038503250276) box10544_13_gram3 box10544_13_gram4
private theorem box10544_13_gram2_checked : box10544_13_gram2.checkToFrom row10544Orientation.signs (fun _ => false) box10544_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box10544_13_gram2_run box10544_13_gram2_left_eq box10544_13_gram2_right_eq box10544_13_gram3_checked box10544_13_gram4_checked

private theorem box10544_13_gram7_run : box10544_13_gram1_right.bind (run row10544Orientation.signs 0 0x0) = box10544_13_gram1_right :=
  run_from_zero row10544Orientation.signs 0 box10544_13_gram1_right

private def box10544_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_13_gram1_right 0 0 7 8 (73038503250276) false).map Grid.toRows)
private def box10544_13_gram7_left : Option (Grid 12) := box10544_13_gram7_leftRows.map Grid.ofRows
private theorem box10544_13_gram7_left_eq : splitChild? row10544Orientation.signs box10544_13_gram1_right 0 0 7 8 (73038503250276) false = box10544_13_gram7_left := by decide +kernel

private def box10544_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_13_gram1_right 0 0 7 8 (73038503250276) true).map Grid.toRows)
private def box10544_13_gram7_right : Option (Grid 12) := box10544_13_gram7_rightRows.map Grid.ofRows
private theorem box10544_13_gram7_right_eq : splitChild? row10544Orientation.signs box10544_13_gram1_right 0 0 7 8 (73038503250276) true = box10544_13_gram7_right := by decide +kernel

private def box10544_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_13_gram7_left.bind (run row10544Orientation.signs 23 0x9487976161b0608761b460b486946498869497b3b183b07364b061b0b480b38760b487b3b183b073b38770838173))).map Grid.toRows)
private def box10544_13_gram8_run0 : Option (Grid 12) := box10544_13_gram8_run0Rows.map Grid.ofRows
private theorem box10544_13_gram8_run0_eq : (box10544_13_gram7_left.bind (run row10544Orientation.signs 23 0x9487976161b0608761b460b486946498869497b3b183b07364b061b0b480b38760b487b3b183b073b38770838173)) = box10544_13_gram8_run0 := by decide +kernel

private theorem box10544_13_gram8_run : box10544_13_gram7_left.bind (run row10544Orientation.signs 23 0x9487976161b0608761b460b486946498869497b3b183b07364b061b0b480b38760b487b3b183b073b38770838173) = box10544_13_gram8_run0 :=
  box10544_13_gram8_run0_eq

def box10544_13_gram8 : Tree 12 := .close 23 0x9487976161b0608761b460b486946498869497b3b183b07364b061b0b480b38760b487b3b183b073b38770838173
private theorem box10544_13_gram8_checked : box10544_13_gram8.checkToFrom row10544Orientation.signs (fun _ => false) box10544_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box10544_13_gram8_run (by decide +kernel)

private def box10544_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_13_gram7_right.bind (run row10544Orientation.signs 2 0x72a8b387))).map Grid.toRows)
private def box10544_13_gram9_run0 : Option (Grid 12) := box10544_13_gram9_run0Rows.map Grid.ofRows
private theorem box10544_13_gram9_run0_eq : (box10544_13_gram7_right.bind (run row10544Orientation.signs 2 0x72a8b387)) = box10544_13_gram9_run0 := by decide +kernel

private theorem box10544_13_gram9_run : box10544_13_gram7_right.bind (run row10544Orientation.signs 2 0x72a8b387) = box10544_13_gram9_run0 :=
  box10544_13_gram9_run0_eq

private def box10544_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_13_gram9_run0 0 0 4 7 (-63010528058231) false).map Grid.toRows)
private def box10544_13_gram9_left : Option (Grid 12) := box10544_13_gram9_leftRows.map Grid.ofRows
private theorem box10544_13_gram9_left_eq : splitChild? row10544Orientation.signs box10544_13_gram9_run0 0 0 4 7 (-63010528058231) false = box10544_13_gram9_left := by decide +kernel

private def box10544_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_13_gram9_run0 0 0 4 7 (-63010528058231) true).map Grid.toRows)
private def box10544_13_gram9_right : Option (Grid 12) := box10544_13_gram9_rightRows.map Grid.ofRows
private theorem box10544_13_gram9_right_eq : splitChild? row10544Orientation.signs box10544_13_gram9_run0 0 0 4 7 (-63010528058231) true = box10544_13_gram9_right := by decide +kernel

private theorem box10544_13_gram10_run : box10544_13_gram9_left.bind (run row10544Orientation.signs 0 0x0) = box10544_13_gram9_left :=
  run_from_zero row10544Orientation.signs 0 box10544_13_gram9_left

private def box10544_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_13_gram9_left 0 0 7 8 (93715873804380) false).map Grid.toRows)
private def box10544_13_gram10_left : Option (Grid 12) := box10544_13_gram10_leftRows.map Grid.ofRows
private theorem box10544_13_gram10_left_eq : splitChild? row10544Orientation.signs box10544_13_gram9_left 0 0 7 8 (93715873804380) false = box10544_13_gram10_left := by decide +kernel

private def box10544_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_13_gram9_left 0 0 7 8 (93715873804380) true).map Grid.toRows)
private def box10544_13_gram10_right : Option (Grid 12) := box10544_13_gram10_rightRows.map Grid.ofRows
private theorem box10544_13_gram10_right_eq : splitChild? row10544Orientation.signs box10544_13_gram9_left 0 0 7 8 (93715873804380) true = box10544_13_gram10_right := by decide +kernel

private def box10544_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_13_gram10_left.bind (run row10544Orientation.signs 4 0xb073b38770838173))).map Grid.toRows)
private def box10544_13_gram11_run0 : Option (Grid 12) := box10544_13_gram11_run0Rows.map Grid.ofRows
private theorem box10544_13_gram11_run0_eq : (box10544_13_gram10_left.bind (run row10544Orientation.signs 4 0xb073b38770838173)) = box10544_13_gram11_run0 := by decide +kernel

private theorem box10544_13_gram11_run : box10544_13_gram10_left.bind (run row10544Orientation.signs 4 0xb073b38770838173) = box10544_13_gram11_run0 :=
  box10544_13_gram11_run0_eq

private def box10544_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_13_gram11_run0 0 0 4 7 (-80674646036183) false).map Grid.toRows)
private def box10544_13_gram11_left : Option (Grid 12) := box10544_13_gram11_leftRows.map Grid.ofRows
private theorem box10544_13_gram11_left_eq : splitChild? row10544Orientation.signs box10544_13_gram11_run0 0 0 4 7 (-80674646036183) false = box10544_13_gram11_left := by decide +kernel

private def box10544_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_13_gram11_run0 0 0 4 7 (-80674646036183) true).map Grid.toRows)
private def box10544_13_gram11_right : Option (Grid 12) := box10544_13_gram11_rightRows.map Grid.ofRows
private theorem box10544_13_gram11_right_eq : splitChild? row10544Orientation.signs box10544_13_gram11_run0 0 0 4 7 (-80674646036183) true = box10544_13_gram11_right := by decide +kernel

private def box10544_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_13_gram11_left.bind (run row10544Orientation.signs 3 0xba8372a8a874))).map Grid.toRows)
private def box10544_13_gram12_run0 : Option (Grid 12) := box10544_13_gram12_run0Rows.map Grid.ofRows
private theorem box10544_13_gram12_run0_eq : (box10544_13_gram11_left.bind (run row10544Orientation.signs 3 0xba8372a8a874)) = box10544_13_gram12_run0 := by decide +kernel

private theorem box10544_13_gram12_run : box10544_13_gram11_left.bind (run row10544Orientation.signs 3 0xba8372a8a874) = box10544_13_gram12_run0 :=
  box10544_13_gram12_run0_eq

private def box10544_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_13_gram12_run0 0 0 7 8 (83377188527328) false).map Grid.toRows)
private def box10544_13_gram12_left : Option (Grid 12) := box10544_13_gram12_leftRows.map Grid.ofRows
private theorem box10544_13_gram12_left_eq : splitChild? row10544Orientation.signs box10544_13_gram12_run0 0 0 7 8 (83377188527328) false = box10544_13_gram12_left := by decide +kernel

private def box10544_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_13_gram12_run0 0 0 7 8 (83377188527328) true).map Grid.toRows)
private def box10544_13_gram12_right : Option (Grid 12) := box10544_13_gram12_rightRows.map Grid.ofRows
private theorem box10544_13_gram12_right_eq : splitChild? row10544Orientation.signs box10544_13_gram12_run0 0 0 7 8 (83377188527328) true = box10544_13_gram12_right := by decide +kernel

private def box10544_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_13_gram12_left.bind (run row10544Orientation.signs 26 0x9084807390629271403172907230431072967096907660b49084b07392714031b6a76497ba87a687b487b38743879784a8747083))).map Grid.toRows)
private def box10544_13_gram13_run0 : Option (Grid 12) := box10544_13_gram13_run0Rows.map Grid.ofRows
private theorem box10544_13_gram13_run0_eq : (box10544_13_gram12_left.bind (run row10544Orientation.signs 26 0x9084807390629271403172907230431072967096907660b49084b07392714031b6a76497ba87a687b487b38743879784a8747083)) = box10544_13_gram13_run0 := by decide +kernel

private theorem box10544_13_gram13_run : box10544_13_gram12_left.bind (run row10544Orientation.signs 26 0x9084807390629271403172907230431072967096907660b49084b07392714031b6a76497ba87a687b487b38743879784a8747083) = box10544_13_gram13_run0 :=
  box10544_13_gram13_run0_eq

def box10544_13_gram13 : Tree 12 := .close 26 0x9084807390629271403172907230431072967096907660b49084b07392714031b6a76497ba87a687b487b38743879784a8747083
private theorem box10544_13_gram13_checked : box10544_13_gram13.checkToFrom row10544Orientation.signs (fun _ => false) box10544_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box10544_13_gram13_run (by decide +kernel)

private def box10544_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_13_gram12_right.bind (run row10544Orientation.signs 23 0x649861b48694649886946498869464988694649886946193b1837183b0739271a687b4876487b387a38797848174))).map Grid.toRows)
private def box10544_13_gram14_run0 : Option (Grid 12) := box10544_13_gram14_run0Rows.map Grid.ofRows
private theorem box10544_13_gram14_run0_eq : (box10544_13_gram12_right.bind (run row10544Orientation.signs 23 0x649861b48694649886946498869464988694649886946193b1837183b0739271a687b4876487b387a38797848174)) = box10544_13_gram14_run0 := by decide +kernel

private theorem box10544_13_gram14_run : box10544_13_gram12_right.bind (run row10544Orientation.signs 23 0x649861b48694649886946498869464988694649886946193b1837183b0739271a687b4876487b387a38797848174) = box10544_13_gram14_run0 :=
  box10544_13_gram14_run0_eq

private def box10544_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_13_gram14_run0 0 0 4 7 (-89506705025159) false).map Grid.toRows)
private def box10544_13_gram14_left : Option (Grid 12) := box10544_13_gram14_leftRows.map Grid.ofRows
private theorem box10544_13_gram14_left_eq : splitChild? row10544Orientation.signs box10544_13_gram14_run0 0 0 4 7 (-89506705025159) false = box10544_13_gram14_left := by decide +kernel

private def box10544_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_13_gram14_run0 0 0 4 7 (-89506705025159) true).map Grid.toRows)
private def box10544_13_gram14_right : Option (Grid 12) := box10544_13_gram14_rightRows.map Grid.ofRows
private theorem box10544_13_gram14_right_eq : splitChild? row10544Orientation.signs box10544_13_gram14_run0 0 0 4 7 (-89506705025159) true = box10544_13_gram14_right := by decide +kernel

private def box10544_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_13_gram14_left.bind (run row10544Orientation.signs 32 0x90629261923132406130638742b6429661b460b486949084b0439271403193a872a86498a3b7b6a763a7ba87b487648743879184a974a874a6748674b1748174))).map Grid.toRows)
private def box10544_13_gram15_run0 : Option (Grid 12) := box10544_13_gram15_run0Rows.map Grid.ofRows
private theorem box10544_13_gram15_run0_eq : (box10544_13_gram14_left.bind (run row10544Orientation.signs 32 0x90629261923132406130638742b6429661b460b486949084b0439271403193a872a86498a3b7b6a763a7ba87b487648743879184a974a874a6748674b1748174)) = box10544_13_gram15_run0 := by decide +kernel

private theorem box10544_13_gram15_run : box10544_13_gram14_left.bind (run row10544Orientation.signs 32 0x90629261923132406130638742b6429661b460b486949084b0439271403193a872a86498a3b7b6a763a7ba87b487648743879184a974a874a6748674b1748174) = box10544_13_gram15_run0 :=
  box10544_13_gram15_run0_eq

def box10544_13_gram15 : Tree 12 := .close 32 0x90629261923132406130638742b6429661b460b486949084b0439271403193a872a86498a3b7b6a763a7ba87b487648743879184a974a874a6748674b1748174
private theorem box10544_13_gram15_checked : box10544_13_gram15.checkToFrom row10544Orientation.signs (fun _ => false) box10544_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box10544_13_gram15_run (by decide +kernel)

private def box10544_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_13_gram14_right.bind (run row10544Orientation.signs 24 0x907660b4709490847093b043906292717261403161b093a8a3b7b6a7ba87b4874387729660b49784a974a874a6746174))).map Grid.toRows)
private def box10544_13_gram16_run0 : Option (Grid 12) := box10544_13_gram16_run0Rows.map Grid.ofRows
private theorem box10544_13_gram16_run0_eq : (box10544_13_gram14_right.bind (run row10544Orientation.signs 24 0x907660b4709490847093b043906292717261403161b093a8a3b7b6a7ba87b4874387729660b49784a974a874a6746174)) = box10544_13_gram16_run0 := by decide +kernel

private theorem box10544_13_gram16_run : box10544_13_gram14_right.bind (run row10544Orientation.signs 24 0x907660b4709490847093b043906292717261403161b093a8a3b7b6a7ba87b4874387729660b49784a974a874a6746174) = box10544_13_gram16_run0 :=
  box10544_13_gram16_run0_eq

def box10544_13_gram16 : Tree 12 := .close 24 0x907660b4709490847093b043906292717261403161b093a8a3b7b6a7ba87b4874387729660b49784a974a874a6746174
private theorem box10544_13_gram16_checked : box10544_13_gram16.checkToFrom row10544Orientation.signs (fun _ => false) box10544_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box10544_13_gram16_run (by decide +kernel)

def box10544_13_gram14 : Tree 12 := .split 23 0x649861b48694649886946498869464988694649886946193b1837183b0739271a687b4876487b387a38797848174 4 7 (-89506705025159) box10544_13_gram15 box10544_13_gram16
private theorem box10544_13_gram14_checked : box10544_13_gram14.checkToFrom row10544Orientation.signs (fun _ => false) box10544_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box10544_13_gram14_run box10544_13_gram14_left_eq box10544_13_gram14_right_eq box10544_13_gram15_checked box10544_13_gram16_checked

def box10544_13_gram12 : Tree 12 := .split 3 0xba8372a8a874 7 8 (83377188527328) box10544_13_gram13 box10544_13_gram14
private theorem box10544_13_gram12_checked : box10544_13_gram12.checkToFrom row10544Orientation.signs (fun _ => false) box10544_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box10544_13_gram12_run box10544_13_gram12_left_eq box10544_13_gram12_right_eq box10544_13_gram13_checked box10544_13_gram14_checked

private def box10544_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_13_gram11_right.bind (run row10544Orientation.signs 32 0x90848073906292719761403161b04310b0877296709661b460b48094709491849084b1838143b04390629271403164b06130612043104387729660b49271403172a843b76497b48797849184a8748174))).map Grid.toRows)
private def box10544_13_gram17_run0 : Option (Grid 12) := box10544_13_gram17_run0Rows.map Grid.ofRows
private theorem box10544_13_gram17_run0_eq : (box10544_13_gram11_right.bind (run row10544Orientation.signs 32 0x90848073906292719761403161b04310b0877296709661b460b48094709491849084b1838143b04390629271403164b06130612043104387729660b49271403172a843b76497b48797849184a8748174)) = box10544_13_gram17_run0 := by decide +kernel

private def box10544_13_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_13_gram17_run0.bind (run row10544Orientation.signs 8 0x90848073906292719761403161b04310))).map Grid.toRows)
private def box10544_13_gram17_run32 : Option (Grid 12) := box10544_13_gram17_run32Rows.map Grid.ofRows
private theorem box10544_13_gram17_run32_eq : (box10544_13_gram17_run0.bind (run row10544Orientation.signs 8 0x90848073906292719761403161b04310)) = box10544_13_gram17_run32 := by decide +kernel

private theorem box10544_13_gram17_run : box10544_13_gram11_right.bind (run row10544Orientation.signs 40 0x90848073906292719761403161b04310b0877296709661b460b48094709491849084b1838143b04390629271403164b06130612043104387729660b49271403172a843b76497b48797849184a8748174) = box10544_13_gram17_run32 :=
  run_from_eq row10544Orientation.signs 32 8 0x90848073906292719761403161b04310b0877296709661b460b48094709491849084b1838143b04390629271403164b06130612043104387729660b49271403172a843b76497b48797849184a8748174 box10544_13_gram17_run0_eq (box10544_13_gram17_run32_eq)

def box10544_13_gram17 : Tree 12 := .close 40 0x90848073906292719761403161b04310b0877296709661b460b48094709491849084b1838143b04390629271403164b06130612043104387729660b49271403172a843b76497b48797849184a8748174
private theorem box10544_13_gram17_checked : box10544_13_gram17.checkToFrom row10544Orientation.signs (fun _ => false) box10544_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box10544_13_gram17_run (by decide +kernel)

def box10544_13_gram11 : Tree 12 := .split 4 0xb073b38770838173 4 7 (-80674646036183) box10544_13_gram12 box10544_13_gram17
private theorem box10544_13_gram11_checked : box10544_13_gram11.checkToFrom row10544Orientation.signs (fun _ => false) box10544_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box10544_13_gram11_run box10544_13_gram11_left_eq box10544_13_gram11_right_eq box10544_13_gram12_checked box10544_13_gram17_checked

private def box10544_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_13_gram10_right.bind (run row10544Orientation.signs 13 0x6498b2658694649865a786946193b18375a872a8a6876487b387))).map Grid.toRows)
private def box10544_13_gram18_run0 : Option (Grid 12) := box10544_13_gram18_run0Rows.map Grid.ofRows
private theorem box10544_13_gram18_run0_eq : (box10544_13_gram10_right.bind (run row10544Orientation.signs 13 0x6498b2658694649865a786946193b18375a872a8a6876487b387)) = box10544_13_gram18_run0 := by decide +kernel

private theorem box10544_13_gram18_run : box10544_13_gram10_right.bind (run row10544Orientation.signs 13 0x6498b2658694649865a786946193b18375a872a8a6876487b387) = box10544_13_gram18_run0 :=
  box10544_13_gram18_run0_eq

private def box10544_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_13_gram18_run0 0 0 4 7 (-80674646036183) false).map Grid.toRows)
private def box10544_13_gram18_left : Option (Grid 12) := box10544_13_gram18_leftRows.map Grid.ofRows
private theorem box10544_13_gram18_left_eq : splitChild? row10544Orientation.signs box10544_13_gram18_run0 0 0 4 7 (-80674646036183) false = box10544_13_gram18_left := by decide +kernel

private def box10544_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_13_gram18_run0 0 0 4 7 (-80674646036183) true).map Grid.toRows)
private def box10544_13_gram18_right : Option (Grid 12) := box10544_13_gram18_rightRows.map Grid.ofRows
private theorem box10544_13_gram18_right_eq : splitChild? row10544Orientation.signs box10544_13_gram18_run0 0 0 4 7 (-80674646036183) true = box10544_13_gram18_right := by decide +kernel

private def box10544_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_13_gram18_left.bind (run row10544Orientation.signs 32 0x409880949062927172614031613021304310321043b96387b98621b4869461846084b1934031431063b8b4986498b6874296b9868694b97192714031649842b686947183439164986487978491848674b1748174))).map Grid.toRows)
private def box10544_13_gram19_run0 : Option (Grid 12) := box10544_13_gram19_run0Rows.map Grid.ofRows
private theorem box10544_13_gram19_run0_eq : (box10544_13_gram18_left.bind (run row10544Orientation.signs 32 0x409880949062927172614031613021304310321043b96387b98621b4869461846084b1934031431063b8b4986498b6874296b9868694b97192714031649842b686947183439164986487978491848674b1748174)) = box10544_13_gram19_run0 := by decide +kernel

private def box10544_13_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_13_gram19_run0.bind (run row10544Orientation.signs 10 0x4098809490629271726140316130213043103210))).map Grid.toRows)
private def box10544_13_gram19_run32 : Option (Grid 12) := box10544_13_gram19_run32Rows.map Grid.ofRows
private theorem box10544_13_gram19_run32_eq : (box10544_13_gram19_run0.bind (run row10544Orientation.signs 10 0x4098809490629271726140316130213043103210)) = box10544_13_gram19_run32 := by decide +kernel

private theorem box10544_13_gram19_run : box10544_13_gram18_left.bind (run row10544Orientation.signs 42 0x409880949062927172614031613021304310321043b96387b98621b4869461846084b1934031431063b8b4986498b6874296b9868694b97192714031649842b686947183439164986487978491848674b1748174) = box10544_13_gram19_run32 :=
  run_from_eq row10544Orientation.signs 32 10 0x409880949062927172614031613021304310321043b96387b98621b4869461846084b1934031431063b8b4986498b6874296b9868694b97192714031649842b686947183439164986487978491848674b1748174 box10544_13_gram19_run0_eq (box10544_13_gram19_run32_eq)

def box10544_13_gram19 : Tree 12 := .close 42 0x409880949062927172614031613021304310321043b96387b98621b4869461846084b1934031431063b8b4986498b6874296b9868694b97192714031649842b686947183439164986487978491848674b1748174
private theorem box10544_13_gram19_checked : box10544_13_gram19.checkToFrom row10544Orientation.signs (fun _ => false) box10544_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box10544_13_gram19_run (by decide +kernel)

private def box10544_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_13_gram18_right.bind (run row10544Orientation.signs 10 0x64988694649886946498869464988694b1748174))).map Grid.toRows)
private def box10544_13_gram20_run0 : Option (Grid 12) := box10544_13_gram20_run0Rows.map Grid.ofRows
private theorem box10544_13_gram20_run0_eq : (box10544_13_gram18_right.bind (run row10544Orientation.signs 10 0x64988694649886946498869464988694b1748174)) = box10544_13_gram20_run0 := by decide +kernel

private theorem box10544_13_gram20_run : box10544_13_gram18_right.bind (run row10544Orientation.signs 10 0x64988694649886946498869464988694b1748174) = box10544_13_gram20_run0 :=
  box10544_13_gram20_run0_eq

private def box10544_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_13_gram20_run0 0 0 7 8 (104054559081432) false).map Grid.toRows)
private def box10544_13_gram20_left : Option (Grid 12) := box10544_13_gram20_leftRows.map Grid.ofRows
private theorem box10544_13_gram20_left_eq : splitChild? row10544Orientation.signs box10544_13_gram20_run0 0 0 7 8 (104054559081432) false = box10544_13_gram20_left := by decide +kernel

private def box10544_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_13_gram20_run0 0 0 7 8 (104054559081432) true).map Grid.toRows)
private def box10544_13_gram20_right : Option (Grid 12) := box10544_13_gram20_rightRows.map Grid.ofRows
private theorem box10544_13_gram20_right_eq : splitChild? row10544Orientation.signs box10544_13_gram20_run0 0 0 7 8 (104054559081432) true = box10544_13_gram20_right := by decide +kernel

private def box10544_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_13_gram20_left.bind (run row10544Orientation.signs 27 0x90629231324043104210429660b4938491849084817471838143b0439271403143104387403172a843b7b487b38797849184a8748174))).map Grid.toRows)
private def box10544_13_gram21_run0 : Option (Grid 12) := box10544_13_gram21_run0Rows.map Grid.ofRows
private theorem box10544_13_gram21_run0_eq : (box10544_13_gram20_left.bind (run row10544Orientation.signs 27 0x90629231324043104210429660b4938491849084817471838143b0439271403143104387403172a843b7b487b38797849184a8748174)) = box10544_13_gram21_run0 := by decide +kernel

private theorem box10544_13_gram21_run : box10544_13_gram20_left.bind (run row10544Orientation.signs 27 0x90629231324043104210429660b4938491849084817471838143b0439271403143104387403172a843b7b487b38797849184a8748174) = box10544_13_gram21_run0 :=
  box10544_13_gram21_run0_eq

def box10544_13_gram21 : Tree 12 := .close 27 0x90629231324043104210429660b4938491849084817471838143b0439271403143104387403172a843b7b487b38797849184a8748174
private theorem box10544_13_gram21_checked : box10544_13_gram21.checkToFrom row10544Orientation.signs (fun _ => false) box10544_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box10544_13_gram21_run (by decide +kernel)

private def box10544_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_13_gram20_right.bind (run row10544Orientation.signs 32 0x40988094906292717261403161302130431043b921b96387b986b26563b4869460846174b193b94340313240431093b86498b6a765a7ba8742b64296b986ba6561b4a8948694a974a674b1837183b9439271403172a8649843b7a687b4876487b3879784867481747183))).map Grid.toRows)
private def box10544_13_gram22_run0 : Option (Grid 12) := box10544_13_gram22_run0Rows.map Grid.ofRows
private theorem box10544_13_gram22_run0_eq : (box10544_13_gram20_right.bind (run row10544Orientation.signs 32 0x40988094906292717261403161302130431043b921b96387b986b26563b4869460846174b193b94340313240431093b86498b6a765a7ba8742b64296b986ba6561b4a8948694a974a674b1837183b9439271403172a8649843b7a687b4876487b3879784867481747183)) = box10544_13_gram22_run0 := by decide +kernel

private def box10544_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_13_gram22_run0.bind (run row10544Orientation.signs 21 0x40988094906292717261403161302130431043b921b96387b986b26563b4869460846174b193b9434031))).map Grid.toRows)
private def box10544_13_gram22_run32 : Option (Grid 12) := box10544_13_gram22_run32Rows.map Grid.ofRows
private theorem box10544_13_gram22_run32_eq : (box10544_13_gram22_run0.bind (run row10544Orientation.signs 21 0x40988094906292717261403161302130431043b921b96387b986b26563b4869460846174b193b9434031)) = box10544_13_gram22_run32 := by decide +kernel

private theorem box10544_13_gram22_run : box10544_13_gram20_right.bind (run row10544Orientation.signs 53 0x40988094906292717261403161302130431043b921b96387b986b26563b4869460846174b193b94340313240431093b86498b6a765a7ba8742b64296b986ba6561b4a8948694a974a674b1837183b9439271403172a8649843b7a687b4876487b3879784867481747183) = box10544_13_gram22_run32 :=
  run_from_eq row10544Orientation.signs 32 21 0x40988094906292717261403161302130431043b921b96387b986b26563b4869460846174b193b94340313240431093b86498b6a765a7ba8742b64296b986ba6561b4a8948694a974a674b1837183b9439271403172a8649843b7a687b4876487b3879784867481747183 box10544_13_gram22_run0_eq (box10544_13_gram22_run32_eq)

def box10544_13_gram22 : Tree 12 := .close 53 0x40988094906292717261403161302130431043b921b96387b986b26563b4869460846174b193b94340313240431093b86498b6a765a7ba8742b64296b986ba6561b4a8948694a974a674b1837183b9439271403172a8649843b7a687b4876487b3879784867481747183
private theorem box10544_13_gram22_checked : box10544_13_gram22.checkToFrom row10544Orientation.signs (fun _ => false) box10544_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box10544_13_gram22_run (by decide +kernel)

def box10544_13_gram20 : Tree 12 := .split 10 0x64988694649886946498869464988694b1748174 7 8 (104054559081432) box10544_13_gram21 box10544_13_gram22
private theorem box10544_13_gram20_checked : box10544_13_gram20.checkToFrom row10544Orientation.signs (fun _ => false) box10544_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box10544_13_gram20_run box10544_13_gram20_left_eq box10544_13_gram20_right_eq box10544_13_gram21_checked box10544_13_gram22_checked

def box10544_13_gram18 : Tree 12 := .split 13 0x6498b2658694649865a786946193b18375a872a8a6876487b387 4 7 (-80674646036183) box10544_13_gram19 box10544_13_gram20
private theorem box10544_13_gram18_checked : box10544_13_gram18.checkToFrom row10544Orientation.signs (fun _ => false) box10544_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box10544_13_gram18_run box10544_13_gram18_left_eq box10544_13_gram18_right_eq box10544_13_gram19_checked box10544_13_gram20_checked

def box10544_13_gram10 : Tree 12 := .split 0 0x0 7 8 (93715873804380) box10544_13_gram11 box10544_13_gram18
private theorem box10544_13_gram10_checked : box10544_13_gram10.checkToFrom row10544Orientation.signs (fun _ => false) box10544_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box10544_13_gram10_run box10544_13_gram10_left_eq box10544_13_gram10_right_eq box10544_13_gram11_checked box10544_13_gram18_checked

private def box10544_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_13_gram9_right.bind (run row10544Orientation.signs 32 0x906292319031324021304310421042a7729660b497849384918481747183b0738143b04343919231403132402130431042106498938491847084b07381434391403132404310421086b99184b94381434391b97140314310918481434391403143109184b18381434391403143b742a791848174))).map Grid.toRows)
private def box10544_13_gram23_run0 : Option (Grid 12) := box10544_13_gram23_run0Rows.map Grid.ofRows
private theorem box10544_13_gram23_run0_eq : (box10544_13_gram9_right.bind (run row10544Orientation.signs 32 0x906292319031324021304310421042a7729660b497849384918481747183b0738143b04343919231403132402130431042106498938491847084b07381434391403132404310421086b99184b94381434391b97140314310918481434391403143109184b18381434391403143b742a791848174)) = box10544_13_gram23_run0 := by decide +kernel

private def box10544_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_13_gram23_run0.bind (run row10544Orientation.signs 26 0x906292319031324021304310421042a7729660b497849384918481747183b0738143b04343919231403132402130431042106498))).map Grid.toRows)
private def box10544_13_gram23_run32 : Option (Grid 12) := box10544_13_gram23_run32Rows.map Grid.ofRows
private theorem box10544_13_gram23_run32_eq : (box10544_13_gram23_run0.bind (run row10544Orientation.signs 26 0x906292319031324021304310421042a7729660b497849384918481747183b0738143b04343919231403132402130431042106498)) = box10544_13_gram23_run32 := by decide +kernel

private theorem box10544_13_gram23_run : box10544_13_gram9_right.bind (run row10544Orientation.signs 58 0x906292319031324021304310421042a7729660b497849384918481747183b0738143b04343919231403132402130431042106498938491847084b07381434391403132404310421086b99184b94381434391b97140314310918481434391403143109184b18381434391403143b742a791848174) = box10544_13_gram23_run32 :=
  run_from_eq row10544Orientation.signs 32 26 0x906292319031324021304310421042a7729660b497849384918481747183b0738143b04343919231403132402130431042106498938491847084b07381434391403132404310421086b99184b94381434391b97140314310918481434391403143109184b18381434391403143b742a791848174 box10544_13_gram23_run0_eq (box10544_13_gram23_run32_eq)

def box10544_13_gram23 : Tree 12 := .close 58 0x906292319031324021304310421042a7729660b497849384918481747183b0738143b04343919231403132402130431042106498938491847084b07381434391403132404310421086b99184b94381434391b97140314310918481434391403143109184b18381434391403143b742a791848174
private theorem box10544_13_gram23_checked : box10544_13_gram23.checkToFrom row10544Orientation.signs (fun _ => false) box10544_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box10544_13_gram23_run (by decide +kernel)

def box10544_13_gram9 : Tree 12 := .split 2 0x72a8b387 4 7 (-63010528058231) box10544_13_gram10 box10544_13_gram23
private theorem box10544_13_gram9_checked : box10544_13_gram9.checkToFrom row10544Orientation.signs (fun _ => false) box10544_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box10544_13_gram9_run box10544_13_gram9_left_eq box10544_13_gram9_right_eq box10544_13_gram10_checked box10544_13_gram23_checked

def box10544_13_gram7 : Tree 12 := .split 0 0x0 7 8 (73038503250276) box10544_13_gram8 box10544_13_gram9
private theorem box10544_13_gram7_checked : box10544_13_gram7.checkToFrom row10544Orientation.signs (fun _ => false) box10544_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box10544_13_gram7_run box10544_13_gram7_left_eq box10544_13_gram7_right_eq box10544_13_gram8_checked box10544_13_gram9_checked

def box10544_13_gram1 : Tree 12 := .split 12 0x6498431086b9814340314310403143104031431040314310 4 7 (-98338764014134) box10544_13_gram2 box10544_13_gram7
private theorem box10544_13_gram1_checked : box10544_13_gram1.checkToFrom row10544Orientation.signs (fun _ => false) box10544_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box10544_13_gram1_run box10544_13_gram1_left_eq box10544_13_gram1_right_eq box10544_13_gram2_checked box10544_13_gram7_checked

private def box10544_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_13_gram0_right.bind (run row10544Orientation.signs 13 0x7183814343104031431075a8649886a764878794403174804310))).map Grid.toRows)
private def box10544_13_gram24_run0 : Option (Grid 12) := box10544_13_gram24_run0Rows.map Grid.ofRows
private theorem box10544_13_gram24_run0_eq : (box10544_13_gram0_right.bind (run row10544Orientation.signs 13 0x7183814343104031431075a8649886a764878794403174804310)) = box10544_13_gram24_run0 := by decide +kernel

private theorem box10544_13_gram24_run : box10544_13_gram0_right.bind (run row10544Orientation.signs 13 0x7183814343104031431075a8649886a764878794403174804310) = box10544_13_gram24_run0 :=
  box10544_13_gram24_run0_eq

private def box10544_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_13_gram24_run0 0 0 4 7 (-81525416787069) false).map Grid.toRows)
private def box10544_13_gram24_left : Option (Grid 12) := box10544_13_gram24_leftRows.map Grid.ofRows
private theorem box10544_13_gram24_left_eq : splitChild? row10544Orientation.signs box10544_13_gram24_run0 0 0 4 7 (-81525416787069) false = box10544_13_gram24_left := by decide +kernel

private def box10544_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_13_gram24_run0 0 0 4 7 (-81525416787069) true).map Grid.toRows)
private def box10544_13_gram24_right : Option (Grid 12) := box10544_13_gram24_rightRows.map Grid.ofRows
private theorem box10544_13_gram24_right_eq : splitChild? row10544Orientation.signs box10544_13_gram24_run0 0 0 4 7 (-81525416787069) true = box10544_13_gram24_right := by decide +kernel

private def box10544_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_13_gram24_left.bind (run row10544Orientation.signs 3 0x649864878674))).map Grid.toRows)
private def box10544_13_gram25_run0 : Option (Grid 12) := box10544_13_gram25_run0Rows.map Grid.ofRows
private theorem box10544_13_gram25_run0_eq : (box10544_13_gram24_left.bind (run row10544Orientation.signs 3 0x649864878674)) = box10544_13_gram25_run0 := by decide +kernel

private theorem box10544_13_gram25_run : box10544_13_gram24_left.bind (run row10544Orientation.signs 3 0x649864878674) = box10544_13_gram25_run0 :=
  box10544_13_gram25_run0_eq

def box10544_13_gram25 : Tree 12 := .close 3 0x649864878674
private theorem box10544_13_gram25_checked : box10544_13_gram25.checkToFrom row10544Orientation.signs (fun _ => false) box10544_13_gram24_left = true :=
  Tree.checkToFrom_close_eq box10544_13_gram25_run (by decide +kernel)

private def box10544_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_13_gram24_right.bind (run row10544Orientation.signs 8 0xba65b073649886a765a7a687b3878794))).map Grid.toRows)
private def box10544_13_gram26_run0 : Option (Grid 12) := box10544_13_gram26_run0Rows.map Grid.ofRows
private theorem box10544_13_gram26_run0_eq : (box10544_13_gram24_right.bind (run row10544Orientation.signs 8 0xba65b073649886a765a7a687b3878794)) = box10544_13_gram26_run0 := by decide +kernel

private theorem box10544_13_gram26_run : box10544_13_gram24_right.bind (run row10544Orientation.signs 8 0xba65b073649886a765a7a687b3878794) = box10544_13_gram26_run0 :=
  box10544_13_gram26_run0_eq

private def box10544_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_13_gram26_run0 0 0 4 7 (-54603854444699) false).map Grid.toRows)
private def box10544_13_gram26_left : Option (Grid 12) := box10544_13_gram26_leftRows.map Grid.ofRows
private theorem box10544_13_gram26_left_eq : splitChild? row10544Orientation.signs box10544_13_gram26_run0 0 0 4 7 (-54603854444699) false = box10544_13_gram26_left := by decide +kernel

private def box10544_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_13_gram26_run0 0 0 4 7 (-54603854444699) true).map Grid.toRows)
private def box10544_13_gram26_right : Option (Grid 12) := box10544_13_gram26_rightRows.map Grid.ofRows
private theorem box10544_13_gram26_right_eq : splitChild? row10544Orientation.signs box10544_13_gram26_run0 0 0 4 7 (-54603854444699) true = box10544_13_gram26_right := by decide +kernel

private def box10544_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_13_gram26_left.bind (run row10544Orientation.signs 32 0x209660b4b09490848073b043b06290627091927172614031613021304310321043b921b963b8b4986498b6a7b986a6b563b4869460846174b19390629271403143b972a86498b6a7b986a6b5ba65b26561b461a48694a1946084a974b1837183b9436498b6a765a7ba87a6876487b387879497848674b1748174))).map Grid.toRows)
private def box10544_13_gram27_run0 : Option (Grid 12) := box10544_13_gram27_run0Rows.map Grid.ofRows
private theorem box10544_13_gram27_run0_eq : (box10544_13_gram26_left.bind (run row10544Orientation.signs 32 0x209660b4b09490848073b043b06290627091927172614031613021304310321043b921b963b8b4986498b6a7b986a6b563b4869460846174b19390629271403143b972a86498b6a7b986a6b5ba65b26561b461a48694a1946084a974b1837183b9436498b6a765a7ba87a6876487b387879497848674b1748174)) = box10544_13_gram27_run0 := by decide +kernel

private def box10544_13_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_13_gram27_run0.bind (run row10544Orientation.signs 29 0x209660b4b09490848073b043b06290627091927172614031613021304310321043b921b963b8b4986498b6a7b986a6b563b4869460846174b193))).map Grid.toRows)
private def box10544_13_gram27_run32 : Option (Grid 12) := box10544_13_gram27_run32Rows.map Grid.ofRows
private theorem box10544_13_gram27_run32_eq : (box10544_13_gram27_run0.bind (run row10544Orientation.signs 29 0x209660b4b09490848073b043b06290627091927172614031613021304310321043b921b963b8b4986498b6a7b986a6b563b4869460846174b193)) = box10544_13_gram27_run32 := by decide +kernel

private theorem box10544_13_gram27_run : box10544_13_gram26_left.bind (run row10544Orientation.signs 61 0x209660b4b09490848073b043b06290627091927172614031613021304310321043b921b963b8b4986498b6a7b986a6b563b4869460846174b19390629271403143b972a86498b6a7b986a6b5ba65b26561b461a48694a1946084a974b1837183b9436498b6a765a7ba87a6876487b387879497848674b1748174) = box10544_13_gram27_run32 :=
  run_from_eq row10544Orientation.signs 32 29 0x209660b4b09490848073b043b06290627091927172614031613021304310321043b921b963b8b4986498b6a7b986a6b563b4869460846174b19390629271403143b972a86498b6a7b986a6b5ba65b26561b461a48694a1946084a974b1837183b9436498b6a765a7ba87a6876487b387879497848674b1748174 box10544_13_gram27_run0_eq (box10544_13_gram27_run32_eq)

def box10544_13_gram27 : Tree 12 := .close 61 0x209660b4b09490848073b043b06290627091927172614031613021304310321043b921b963b8b4986498b6a7b986a6b563b4869460846174b19390629271403143b972a86498b6a7b986a6b5ba65b26561b461a48694a1946084a974b1837183b9436498b6a765a7ba87a6876487b387879497848674b1748174
private theorem box10544_13_gram27_checked : box10544_13_gram27.checkToFrom row10544Orientation.signs (fun _ => false) box10544_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box10544_13_gram27_run (by decide +kernel)

private def box10544_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_13_gram26_right.bind (run row10544Orientation.signs 32 0x7430431040988094709480739062709192719031703140312130431072a860849174718382738143906292714031324043106084718381434391403172a8649886a742a782b642b6a6b58194917471838143439172a8b6a7a6b5ba659174b6a765a7a687a6b587949784ba74))).map Grid.toRows)
private def box10544_13_gram28_run0 : Option (Grid 12) := box10544_13_gram28_run0Rows.map Grid.ofRows
private theorem box10544_13_gram28_run0_eq : (box10544_13_gram26_right.bind (run row10544Orientation.signs 32 0x7430431040988094709480739062709192719031703140312130431072a860849174718382738143906292714031324043106084718381434391403172a8649886a742a782b642b6a6b58194917471838143439172a8b6a7a6b5ba659174b6a765a7a687a6b587949784ba74)) = box10544_13_gram28_run0 := by decide +kernel

private def box10544_13_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_13_gram28_run0.bind (run row10544Orientation.signs 22 0x7430431040988094709480739062709192719031703140312130431072a86084917471838273814390629271))).map Grid.toRows)
private def box10544_13_gram28_run32 : Option (Grid 12) := box10544_13_gram28_run32Rows.map Grid.ofRows
private theorem box10544_13_gram28_run32_eq : (box10544_13_gram28_run0.bind (run row10544Orientation.signs 22 0x7430431040988094709480739062709192719031703140312130431072a86084917471838273814390629271)) = box10544_13_gram28_run32 := by decide +kernel

private theorem box10544_13_gram28_run : box10544_13_gram26_right.bind (run row10544Orientation.signs 54 0x7430431040988094709480739062709192719031703140312130431072a860849174718382738143906292714031324043106084718381434391403172a8649886a742a782b642b6a6b58194917471838143439172a8b6a7a6b5ba659174b6a765a7a687a6b587949784ba74) = box10544_13_gram28_run32 :=
  run_from_eq row10544Orientation.signs 32 22 0x7430431040988094709480739062709192719031703140312130431072a860849174718382738143906292714031324043106084718381434391403172a8649886a742a782b642b6a6b58194917471838143439172a8b6a7a6b5ba659174b6a765a7a687a6b587949784ba74 box10544_13_gram28_run0_eq (box10544_13_gram28_run32_eq)

def box10544_13_gram28 : Tree 12 := .close 54 0x7430431040988094709480739062709192719031703140312130431072a860849174718382738143906292714031324043106084718381434391403172a8649886a742a782b642b6a6b58194917471838143439172a8b6a7a6b5ba659174b6a765a7a687a6b587949784ba74
private theorem box10544_13_gram28_checked : box10544_13_gram28.checkToFrom row10544Orientation.signs (fun _ => false) box10544_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box10544_13_gram28_run (by decide +kernel)

def box10544_13_gram26 : Tree 12 := .split 8 0xba65b073649886a765a7a687b3878794 4 7 (-54603854444699) box10544_13_gram27 box10544_13_gram28
private theorem box10544_13_gram26_checked : box10544_13_gram26.checkToFrom row10544Orientation.signs (fun _ => false) box10544_13_gram24_right = true :=
  Tree.checkToFrom_split_eq box10544_13_gram26_run box10544_13_gram26_left_eq box10544_13_gram26_right_eq box10544_13_gram27_checked box10544_13_gram28_checked

def box10544_13_gram24 : Tree 12 := .split 13 0x7183814343104031431075a8649886a764878794403174804310 4 7 (-81525416787069) box10544_13_gram25 box10544_13_gram26
private theorem box10544_13_gram24_checked : box10544_13_gram24.checkToFrom row10544Orientation.signs (fun _ => false) box10544_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box10544_13_gram24_run box10544_13_gram24_left_eq box10544_13_gram24_right_eq box10544_13_gram25_checked box10544_13_gram26_checked

def box10544_13_gram0 : Tree 12 := .split 20 0x3210403121304310321040312130431032107093903140312130321085b682b6a083908343912130 7 8 (114393244358484) box10544_13_gram1 box10544_13_gram24
private theorem box10544_13_gram0_checked : box10544_13_gram0.checkToFrom row10544Orientation.signs (fun _ => false) box10544_13_start = true :=
  Tree.checkToFrom_split_eq box10544_13_gram0_run box10544_13_gram0_left_eq box10544_13_gram0_right_eq box10544_13_gram1_checked box10544_13_gram24_checked

def box10544_13 : CoherenceTree 12 := .box box10544_13_gram0

theorem box10544_13_checked : box10544_13.withAngles row10544Pattern row10544Orientation.signs row10544Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10544Pattern) (s := row10544Orientation.signs) (cuts := row10544Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box10544_13_gram0)
    box10544_13_start_eq box10544_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
