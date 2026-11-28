module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13229 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13229_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13229Pattern row13229Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box13229_15_start : Option (Grid 12) := box13229_15_startRows.map Grid.ofRows
private theorem box13229_15_start_eq : (some (angleStart row13229Pattern row13229Cuts (209329421742506, 209698857649439))) = box13229_15_start := by decide +kernel

private def box13229_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_start.bind (run row13229Orientation.signs 10 0xa296321092a6a29692a6a29661a4b694a0832130))).map Grid.toRows)
private def box13229_15_gram0_run0 : Option (Grid 12) := box13229_15_gram0_run0Rows.map Grid.ofRows
private theorem box13229_15_gram0_run0_eq : (box13229_15_start.bind (run row13229Orientation.signs 10 0xa296321092a6a29692a6a29661a4b694a0832130)) = box13229_15_gram0_run0 := by decide +kernel

private theorem box13229_15_gram0_run : box13229_15_start.bind (run row13229Orientation.signs 10 0xa296321092a6a29692a6a29661a4b694a0832130) = box13229_15_gram0_run0 :=
  box13229_15_gram0_run0_eq

private def box13229_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram0_run0 0 0 3 10 (-112202732696810) false).map Grid.toRows)
private def box13229_15_gram0_left : Option (Grid 12) := box13229_15_gram0_leftRows.map Grid.ofRows
private theorem box13229_15_gram0_left_eq : splitChild? row13229Orientation.signs box13229_15_gram0_run0 0 0 3 10 (-112202732696810) false = box13229_15_gram0_left := by decide +kernel

private def box13229_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram0_run0 0 0 3 10 (-112202732696810) true).map Grid.toRows)
private def box13229_15_gram0_right : Option (Grid 12) := box13229_15_gram0_rightRows.map Grid.ofRows
private theorem box13229_15_gram0_right_eq : splitChild? row13229Orientation.signs box13229_15_gram0_run0 0 0 3 10 (-112202732696810) true = box13229_15_gram0_right := by decide +kernel

private def box13229_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram0_left.bind (run row13229Orientation.signs 5 0xb3a7a394a083ba4343a1))).map Grid.toRows)
private def box13229_15_gram1_run0 : Option (Grid 12) := box13229_15_gram1_run0Rows.map Grid.ofRows
private theorem box13229_15_gram1_run0_eq : (box13229_15_gram0_left.bind (run row13229Orientation.signs 5 0xb3a7a394a083ba4343a1)) = box13229_15_gram1_run0 := by decide +kernel

private theorem box13229_15_gram1_run : box13229_15_gram0_left.bind (run row13229Orientation.signs 5 0xb3a7a394a083ba4343a1) = box13229_15_gram1_run0 :=
  box13229_15_gram1_run0_eq

private def box13229_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram1_run0 0 0 3 4 (81724897360430) false).map Grid.toRows)
private def box13229_15_gram1_left : Option (Grid 12) := box13229_15_gram1_leftRows.map Grid.ofRows
private theorem box13229_15_gram1_left_eq : splitChild? row13229Orientation.signs box13229_15_gram1_run0 0 0 3 4 (81724897360430) false = box13229_15_gram1_left := by decide +kernel

private def box13229_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram1_run0 0 0 3 4 (81724897360430) true).map Grid.toRows)
private def box13229_15_gram1_right : Option (Grid 12) := box13229_15_gram1_rightRows.map Grid.ofRows
private theorem box13229_15_gram1_right_eq : splitChild? row13229Orientation.signs box13229_15_gram1_run0 0 0 3 4 (81724897360430) true = box13229_15_gram1_right := by decide +kernel

private theorem box13229_15_gram2_run : box13229_15_gram1_left.bind (run row13229Orientation.signs 0 0x0) = box13229_15_gram1_left :=
  run_from_zero row13229Orientation.signs 0 box13229_15_gram1_left

private def box13229_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram1_left 0 0 3 4 (55800634657016) false).map Grid.toRows)
private def box13229_15_gram2_left : Option (Grid 12) := box13229_15_gram2_leftRows.map Grid.ofRows
private theorem box13229_15_gram2_left_eq : splitChild? row13229Orientation.signs box13229_15_gram1_left 0 0 3 4 (55800634657016) false = box13229_15_gram2_left := by decide +kernel

private def box13229_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram1_left 0 0 3 4 (55800634657016) true).map Grid.toRows)
private def box13229_15_gram2_right : Option (Grid 12) := box13229_15_gram2_rightRows.map Grid.ofRows
private theorem box13229_15_gram2_right_eq : splitChild? row13229Orientation.signs box13229_15_gram1_left 0 0 3 4 (55800634657016) true = box13229_15_gram2_right := by decide +kernel

private def box13229_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram2_left.bind (run row13229Orientation.signs 3 0x63a4a3946394))).map Grid.toRows)
private def box13229_15_gram3_run0 : Option (Grid 12) := box13229_15_gram3_run0Rows.map Grid.ofRows
private theorem box13229_15_gram3_run0_eq : (box13229_15_gram2_left.bind (run row13229Orientation.signs 3 0x63a4a3946394)) = box13229_15_gram3_run0 := by decide +kernel

private theorem box13229_15_gram3_run : box13229_15_gram2_left.bind (run row13229Orientation.signs 3 0x63a4a3946394) = box13229_15_gram3_run0 :=
  box13229_15_gram3_run0_eq

private def box13229_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram3_run0 0 0 3 10 (-132697834575950) false).map Grid.toRows)
private def box13229_15_gram3_left : Option (Grid 12) := box13229_15_gram3_leftRows.map Grid.ofRows
private theorem box13229_15_gram3_left_eq : splitChild? row13229Orientation.signs box13229_15_gram3_run0 0 0 3 10 (-132697834575950) false = box13229_15_gram3_left := by decide +kernel

private def box13229_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram3_run0 0 0 3 10 (-132697834575950) true).map Grid.toRows)
private def box13229_15_gram3_right : Option (Grid 12) := box13229_15_gram3_rightRows.map Grid.ofRows
private theorem box13229_15_gram3_right_eq : splitChild? row13229Orientation.signs box13229_15_gram3_run0 0 0 3 10 (-132697834575950) true = box13229_15_gram3_right := by decide +kernel

private def box13229_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram3_left.bind (run row13229Orientation.signs 32 0x53a8a54332a053a892a6a286a5438243a03132a090a68694a1949164a8b384b3a2634263a03132a0613086b953b7b3a742b5a194ba6460a3b263b943b6439143b3a793a463a484a391a381a3a083ba43a031))).map Grid.toRows)
private def box13229_15_gram4_run0 : Option (Grid 12) := box13229_15_gram4_run0Rows.map Grid.ofRows
private theorem box13229_15_gram4_run0_eq : (box13229_15_gram3_left.bind (run row13229Orientation.signs 32 0x53a8a54332a053a892a6a286a5438243a03132a090a68694a1949164a8b384b3a2634263a03132a0613086b953b7b3a742b5a194ba6460a3b263b943b6439143b3a793a463a484a391a381a3a083ba43a031)) = box13229_15_gram4_run0 := by decide +kernel

private def box13229_15_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram4_run0.bind (run row13229Orientation.signs 9 0x53a8a54332a053a892a6a286a5438243a031))).map Grid.toRows)
private def box13229_15_gram4_run32 : Option (Grid 12) := box13229_15_gram4_run32Rows.map Grid.ofRows
private theorem box13229_15_gram4_run32_eq : (box13229_15_gram4_run0.bind (run row13229Orientation.signs 9 0x53a8a54332a053a892a6a286a5438243a031)) = box13229_15_gram4_run32 := by decide +kernel

private theorem box13229_15_gram4_run : box13229_15_gram3_left.bind (run row13229Orientation.signs 41 0x53a8a54332a053a892a6a286a5438243a03132a090a68694a1949164a8b384b3a2634263a03132a0613086b953b7b3a742b5a194ba6460a3b263b943b6439143b3a793a463a484a391a381a3a083ba43a031) = box13229_15_gram4_run32 :=
  run_from_eq row13229Orientation.signs 32 9 0x53a8a54332a053a892a6a286a5438243a03132a090a68694a1949164a8b384b3a2634263a03132a0613086b953b7b3a742b5a194ba6460a3b263b943b6439143b3a793a463a484a391a381a3a083ba43a031 box13229_15_gram4_run0_eq (box13229_15_gram4_run32_eq)

private def box13229_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram4_run32 0 0 3 4 (42838503305309) false).map Grid.toRows)
private def box13229_15_gram4_left : Option (Grid 12) := box13229_15_gram4_leftRows.map Grid.ofRows
private theorem box13229_15_gram4_left_eq : splitChild? row13229Orientation.signs box13229_15_gram4_run32 0 0 3 4 (42838503305309) false = box13229_15_gram4_left := by decide +kernel

private def box13229_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram4_run32 0 0 3 4 (42838503305309) true).map Grid.toRows)
private def box13229_15_gram4_right : Option (Grid 12) := box13229_15_gram4_rightRows.map Grid.ofRows
private theorem box13229_15_gram4_right_eq : splitChild? row13229Orientation.signs box13229_15_gram4_run32 0 0 3 4 (42838503305309) true = box13229_15_gram4_right := by decide +kernel

private def box13229_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram4_left.bind (run row13229Orientation.signs 32 0xa852a83282a13241a2302130432082b932b942a9a5b7b3a792a6a296a194ba64926432649164a8b375b392b342b34263b943b6439143b632a0313240613053a892a6a28693a463a48694a3946394ba6484b342b3b2934263b943b843b643a543824360434031))).map Grid.toRows)
private def box13229_15_gram5_run0 : Option (Grid 12) := box13229_15_gram5_run0Rows.map Grid.ofRows
private theorem box13229_15_gram5_run0_eq : (box13229_15_gram4_left.bind (run row13229Orientation.signs 32 0xa852a83282a13241a2302130432082b932b942a9a5b7b3a792a6a296a194ba64926432649164a8b375b392b342b34263b943b6439143b632a0313240613053a892a6a28693a463a48694a3946394ba6484b342b3b2934263b943b843b643a543824360434031)) = box13229_15_gram5_run0 := by decide +kernel

private def box13229_15_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram5_run0.bind (run row13229Orientation.signs 19 0xa852a83282a13241a2302130432082b932b942a9a5b7b3a792a6a296a194ba64926432649164))).map Grid.toRows)
private def box13229_15_gram5_run32 : Option (Grid 12) := box13229_15_gram5_run32Rows.map Grid.ofRows
private theorem box13229_15_gram5_run32_eq : (box13229_15_gram5_run0.bind (run row13229Orientation.signs 19 0xa852a83282a13241a2302130432082b932b942a9a5b7b3a792a6a296a194ba64926432649164)) = box13229_15_gram5_run32 := by decide +kernel

private theorem box13229_15_gram5_run : box13229_15_gram4_left.bind (run row13229Orientation.signs 51 0xa852a83282a13241a2302130432082b932b942a9a5b7b3a792a6a296a194ba64926432649164a8b375b392b342b34263b943b6439143b632a0313240613053a892a6a28693a463a48694a3946394ba6484b342b3b2934263b943b843b643a543824360434031) = box13229_15_gram5_run32 :=
  run_from_eq row13229Orientation.signs 32 19 0xa852a83282a13241a2302130432082b932b942a9a5b7b3a792a6a296a194ba64926432649164a8b375b392b342b34263b943b6439143b632a0313240613053a892a6a28693a463a48694a3946394ba6484b342b3b2934263b943b843b643a543824360434031 box13229_15_gram5_run0_eq (box13229_15_gram5_run32_eq)

def box13229_15_gram5 : Tree 12 := .close 51 0xa852a83282a13241a2302130432082b932b942a9a5b7b3a792a6a296a194ba64926432649164a8b375b392b342b34263b943b6439143b632a0313240613053a892a6a28693a463a48694a3946394ba6484b342b3b2934263b943b843b643a543824360434031
private theorem box13229_15_gram5_checked : box13229_15_gram5.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box13229_15_gram5_run (by decide +kernel)

private def box13229_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram4_right.bind (run row13229Orientation.signs 7 0xa096a086869484a3904360434031))).map Grid.toRows)
private def box13229_15_gram6_run0 : Option (Grid 12) := box13229_15_gram6_run0Rows.map Grid.ofRows
private theorem box13229_15_gram6_run0_eq : (box13229_15_gram4_right.bind (run row13229Orientation.signs 7 0xa096a086869484a3904360434031)) = box13229_15_gram6_run0 := by decide +kernel

private theorem box13229_15_gram6_run : box13229_15_gram4_right.bind (run row13229Orientation.signs 7 0xa096a086869484a3904360434031) = box13229_15_gram6_run0 :=
  box13229_15_gram6_run0_eq

def box13229_15_gram6 : Tree 12 := .close 7 0xa096a086869484a3904360434031
private theorem box13229_15_gram6_checked : box13229_15_gram6.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box13229_15_gram6_run (by decide +kernel)

def box13229_15_gram4 : Tree 12 := .split 41 0x53a8a54332a053a892a6a286a5438243a03132a090a68694a1949164a8b384b3a2634263a03132a0613086b953b7b3a742b5a194ba6460a3b263b943b6439143b3a793a463a484a391a381a3a083ba43a031 3 4 (42838503305309) box13229_15_gram5 box13229_15_gram6
private theorem box13229_15_gram4_checked : box13229_15_gram4.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box13229_15_gram4_run box13229_15_gram4_left_eq box13229_15_gram4_right_eq box13229_15_gram5_checked box13229_15_gram6_checked

private theorem box13229_15_gram7_run : box13229_15_gram3_right.bind (run row13229Orientation.signs 0 0x0) = box13229_15_gram3_right :=
  run_from_zero row13229Orientation.signs 0 box13229_15_gram3_right

private def box13229_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram3_right 0 0 3 4 (42838503305309) false).map Grid.toRows)
private def box13229_15_gram7_left : Option (Grid 12) := box13229_15_gram7_leftRows.map Grid.ofRows
private theorem box13229_15_gram7_left_eq : splitChild? row13229Orientation.signs box13229_15_gram3_right 0 0 3 4 (42838503305309) false = box13229_15_gram7_left := by decide +kernel

private def box13229_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram3_right 0 0 3 4 (42838503305309) true).map Grid.toRows)
private def box13229_15_gram7_right : Option (Grid 12) := box13229_15_gram7_rightRows.map Grid.ofRows
private theorem box13229_15_gram7_right_eq : splitChild? row13229Orientation.signs box13229_15_gram3_right 0 0 3 4 (42838503305309) true = box13229_15_gram7_right := by decide +kernel

private def box13229_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram7_left.bind (run row13229Orientation.signs 17 0x213032404210213032404263324042633240426342b5b263b64332a063a4a0434031))).map Grid.toRows)
private def box13229_15_gram8_run0 : Option (Grid 12) := box13229_15_gram8_run0Rows.map Grid.ofRows
private theorem box13229_15_gram8_run0_eq : (box13229_15_gram7_left.bind (run row13229Orientation.signs 17 0x213032404210213032404263324042633240426342b5b263b64332a063a4a0434031)) = box13229_15_gram8_run0 := by decide +kernel

private theorem box13229_15_gram8_run : box13229_15_gram7_left.bind (run row13229Orientation.signs 17 0x213032404210213032404263324042633240426342b5b263b64332a063a4a0434031) = box13229_15_gram8_run0 :=
  box13229_15_gram8_run0_eq

private def box13229_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram8_run0 0 0 3 10 (-122450283636380) false).map Grid.toRows)
private def box13229_15_gram8_left : Option (Grid 12) := box13229_15_gram8_leftRows.map Grid.ofRows
private theorem box13229_15_gram8_left_eq : splitChild? row13229Orientation.signs box13229_15_gram8_run0 0 0 3 10 (-122450283636380) false = box13229_15_gram8_left := by decide +kernel

private def box13229_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram8_run0 0 0 3 10 (-122450283636380) true).map Grid.toRows)
private def box13229_15_gram8_right : Option (Grid 12) := box13229_15_gram8_rightRows.map Grid.ofRows
private theorem box13229_15_gram8_right_eq : splitChild? row13229Orientation.signs box13229_15_gram8_run0 0 0 3 10 (-122450283636380) true = box13229_15_gram8_right := by decide +kernel

private def box13229_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram8_left.bind (run row13229Orientation.signs 32 0xa521213032ba32b9b2a951a8a5b7b3a792a6a296b9a4ba6492643264a8b375b342b34263ba43a54363425342b6323240b3a792a6a296ba6492b342b3b6323240b3a792a651b4b9a4a194ba6442b35483a2634263ba43b2439143b6323240b3a793a463a484a342a381a3ba43b24332404210))).map Grid.toRows)
private def box13229_15_gram9_run0 : Option (Grid 12) := box13229_15_gram9_run0Rows.map Grid.ofRows
private theorem box13229_15_gram9_run0_eq : (box13229_15_gram8_left.bind (run row13229Orientation.signs 32 0xa521213032ba32b9b2a951a8a5b7b3a792a6a296b9a4ba6492643264a8b375b342b34263ba43a54363425342b6323240b3a792a6a296ba6492b342b3b6323240b3a792a651b4b9a4a194ba6442b35483a2634263ba43b2439143b6323240b3a793a463a484a342a381a3ba43b24332404210)) = box13229_15_gram9_run0 := by decide +kernel

private def box13229_15_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram9_run0.bind (run row13229Orientation.signs 25 0xa521213032ba32b9b2a951a8a5b7b3a792a6a296b9a4ba6492643264a8b375b342b34263ba43a54363425342b6323240b3a7))).map Grid.toRows)
private def box13229_15_gram9_run32 : Option (Grid 12) := box13229_15_gram9_run32Rows.map Grid.ofRows
private theorem box13229_15_gram9_run32_eq : (box13229_15_gram9_run0.bind (run row13229Orientation.signs 25 0xa521213032ba32b9b2a951a8a5b7b3a792a6a296b9a4ba6492643264a8b375b342b34263ba43a54363425342b6323240b3a7)) = box13229_15_gram9_run32 := by decide +kernel

private theorem box13229_15_gram9_run : box13229_15_gram8_left.bind (run row13229Orientation.signs 57 0xa521213032ba32b9b2a951a8a5b7b3a792a6a296b9a4ba6492643264a8b375b342b34263ba43a54363425342b6323240b3a792a6a296ba6492b342b3b6323240b3a792a651b4b9a4a194ba6442b35483a2634263ba43b2439143b6323240b3a793a463a484a342a381a3ba43b24332404210) = box13229_15_gram9_run32 :=
  run_from_eq row13229Orientation.signs 32 25 0xa521213032ba32b9b2a951a8a5b7b3a792a6a296b9a4ba6492643264a8b375b342b34263ba43a54363425342b6323240b3a792a6a296ba6492b342b3b6323240b3a792a651b4b9a4a194ba6442b35483a2634263ba43b2439143b6323240b3a793a463a484a342a381a3ba43b24332404210 box13229_15_gram9_run0_eq (box13229_15_gram9_run32_eq)

def box13229_15_gram9 : Tree 12 := .close 57 0xa521213032ba32b9b2a951a8a5b7b3a792a6a296b9a4ba6492643264a8b375b342b34263ba43a54363425342b6323240b3a792a6a296ba6492b342b3b6323240b3a792a651b4b9a4a194ba6442b35483a2634263ba43b2439143b6323240b3a793a463a484a342a381a3ba43b24332404210
private theorem box13229_15_gram9_checked : box13229_15_gram9.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box13229_15_gram9_run (by decide +kernel)

private def box13229_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram8_right.bind (run row13229Orientation.signs 31 0x206442b340b3b043b062b0426042b3a7ba6442b3b643b243b6323240b3a7ba6442b34263b6323240b3a742b3b2634263ba43604332404210b3a763a4ba43))).map Grid.toRows)
private def box13229_15_gram10_run0 : Option (Grid 12) := box13229_15_gram10_run0Rows.map Grid.ofRows
private theorem box13229_15_gram10_run0_eq : (box13229_15_gram8_right.bind (run row13229Orientation.signs 31 0x206442b340b3b043b062b0426042b3a7ba6442b3b643b243b6323240b3a7ba6442b34263b6323240b3a742b3b2634263ba43604332404210b3a763a4ba43)) = box13229_15_gram10_run0 := by decide +kernel

private theorem box13229_15_gram10_run : box13229_15_gram8_right.bind (run row13229Orientation.signs 31 0x206442b340b3b043b062b0426042b3a7ba6442b3b643b243b6323240b3a7ba6442b34263b6323240b3a742b3b2634263ba43604332404210b3a763a4ba43) = box13229_15_gram10_run0 :=
  box13229_15_gram10_run0_eq

def box13229_15_gram10 : Tree 12 := .close 31 0x206442b340b3b043b062b0426042b3a7ba6442b3b643b243b6323240b3a7ba6442b34263b6323240b3a742b3b2634263ba43604332404210b3a763a4ba43
private theorem box13229_15_gram10_checked : box13229_15_gram10.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box13229_15_gram10_run (by decide +kernel)

def box13229_15_gram8 : Tree 12 := .split 17 0x213032404210213032404263324042633240426342b5b263b64332a063a4a0434031 3 10 (-122450283636380) box13229_15_gram9 box13229_15_gram10
private theorem box13229_15_gram8_checked : box13229_15_gram8.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box13229_15_gram8_run box13229_15_gram8_left_eq box13229_15_gram8_right_eq box13229_15_gram9_checked box13229_15_gram10_checked

private def box13229_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram7_right.bind (run row13229Orientation.signs 7 0x604360323260634063a460434031))).map Grid.toRows)
private def box13229_15_gram11_run0 : Option (Grid 12) := box13229_15_gram11_run0Rows.map Grid.ofRows
private theorem box13229_15_gram11_run0_eq : (box13229_15_gram7_right.bind (run row13229Orientation.signs 7 0x604360323260634063a460434031)) = box13229_15_gram11_run0 := by decide +kernel

private theorem box13229_15_gram11_run : box13229_15_gram7_right.bind (run row13229Orientation.signs 7 0x604360323260634063a460434031) = box13229_15_gram11_run0 :=
  box13229_15_gram11_run0_eq

def box13229_15_gram11 : Tree 12 := .close 7 0x604360323260634063a460434031
private theorem box13229_15_gram11_checked : box13229_15_gram11.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram7_right = true :=
  Tree.checkToFrom_close_eq box13229_15_gram11_run (by decide +kernel)

def box13229_15_gram7 : Tree 12 := .split 0 0x0 3 4 (42838503305309) box13229_15_gram8 box13229_15_gram11
private theorem box13229_15_gram7_checked : box13229_15_gram7.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box13229_15_gram7_run box13229_15_gram7_left_eq box13229_15_gram7_right_eq box13229_15_gram8_checked box13229_15_gram11_checked

def box13229_15_gram3 : Tree 12 := .split 3 0x63a4a3946394 3 10 (-132697834575950) box13229_15_gram4 box13229_15_gram7
private theorem box13229_15_gram3_checked : box13229_15_gram3.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box13229_15_gram3_run box13229_15_gram3_left_eq box13229_15_gram3_right_eq box13229_15_gram4_checked box13229_15_gram7_checked

private def box13229_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram2_right.bind (run row13229Orientation.signs 5 0x6430604363a463944031))).map Grid.toRows)
private def box13229_15_gram12_run0 : Option (Grid 12) := box13229_15_gram12_run0Rows.map Grid.ofRows
private theorem box13229_15_gram12_run0_eq : (box13229_15_gram2_right.bind (run row13229Orientation.signs 5 0x6430604363a463944031)) = box13229_15_gram12_run0 := by decide +kernel

private theorem box13229_15_gram12_run : box13229_15_gram2_right.bind (run row13229Orientation.signs 5 0x6430604363a463944031) = box13229_15_gram12_run0 :=
  box13229_15_gram12_run0_eq

def box13229_15_gram12 : Tree 12 := .close 5 0x6430604363a463944031
private theorem box13229_15_gram12_checked : box13229_15_gram12.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram2_right = true :=
  Tree.checkToFrom_close_eq box13229_15_gram12_run (by decide +kernel)

def box13229_15_gram2 : Tree 12 := .split 0 0x0 3 4 (55800634657016) box13229_15_gram3 box13229_15_gram12
private theorem box13229_15_gram2_checked : box13229_15_gram2.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box13229_15_gram2_run box13229_15_gram2_left_eq box13229_15_gram2_right_eq box13229_15_gram3_checked box13229_15_gram12_checked

private def box13229_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram1_right.bind (run row13229Orientation.signs 17 0x40636043403163b943a960b8b085b9a4b6a486a493a463a4b8a384a3ba43b0434031))).map Grid.toRows)
private def box13229_15_gram13_run0 : Option (Grid 12) := box13229_15_gram13_run0Rows.map Grid.ofRows
private theorem box13229_15_gram13_run0_eq : (box13229_15_gram1_right.bind (run row13229Orientation.signs 17 0x40636043403163b943a960b8b085b9a4b6a486a493a463a4b8a384a3ba43b0434031)) = box13229_15_gram13_run0 := by decide +kernel

private theorem box13229_15_gram13_run : box13229_15_gram1_right.bind (run row13229Orientation.signs 17 0x40636043403163b943a960b8b085b9a4b6a486a493a463a4b8a384a3ba43b0434031) = box13229_15_gram13_run0 :=
  box13229_15_gram13_run0_eq

def box13229_15_gram13 : Tree 12 := .close 17 0x40636043403163b943a960b8b085b9a4b6a486a493a463a4b8a384a3ba43b0434031
private theorem box13229_15_gram13_checked : box13229_15_gram13.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box13229_15_gram13_run (by decide +kernel)

def box13229_15_gram1 : Tree 12 := .split 5 0xb3a7a394a083ba4343a1 3 4 (81724897360430) box13229_15_gram2 box13229_15_gram13
private theorem box13229_15_gram1_checked : box13229_15_gram1.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box13229_15_gram1_run box13229_15_gram1_left_eq box13229_15_gram1_right_eq box13229_15_gram2_checked box13229_15_gram13_checked

private theorem box13229_15_gram14_run : box13229_15_gram0_right.bind (run row13229Orientation.signs 0 0x0) = box13229_15_gram0_right :=
  run_from_zero row13229Orientation.signs 0 box13229_15_gram0_right

private def box13229_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram0_right 0 0 3 4 (107157470436225) false).map Grid.toRows)
private def box13229_15_gram14_left : Option (Grid 12) := box13229_15_gram14_leftRows.map Grid.ofRows
private theorem box13229_15_gram14_left_eq : splitChild? row13229Orientation.signs box13229_15_gram0_right 0 0 3 4 (107157470436225) false = box13229_15_gram14_left := by decide +kernel

private def box13229_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram0_right 0 0 3 4 (107157470436225) true).map Grid.toRows)
private def box13229_15_gram14_right : Option (Grid 12) := box13229_15_gram14_rightRows.map Grid.ofRows
private theorem box13229_15_gram14_right_eq : splitChild? row13229Orientation.signs box13229_15_gram0_right 0 0 3 4 (107157470436225) true = box13229_15_gram14_right := by decide +kernel

private def box13229_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram14_left.bind (run row13229Orientation.signs 1 0x4031))).map Grid.toRows)
private def box13229_15_gram15_run0 : Option (Grid 12) := box13229_15_gram15_run0Rows.map Grid.ofRows
private theorem box13229_15_gram15_run0_eq : (box13229_15_gram14_left.bind (run row13229Orientation.signs 1 0x4031)) = box13229_15_gram15_run0 := by decide +kernel

private theorem box13229_15_gram15_run : box13229_15_gram14_left.bind (run row13229Orientation.signs 1 0x4031) = box13229_15_gram15_run0 :=
  box13229_15_gram15_run0_eq

private def box13229_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram15_run0 0 0 3 10 (-71039552325206) false).map Grid.toRows)
private def box13229_15_gram15_left : Option (Grid 12) := box13229_15_gram15_leftRows.map Grid.ofRows
private theorem box13229_15_gram15_left_eq : splitChild? row13229Orientation.signs box13229_15_gram15_run0 0 0 3 10 (-71039552325206) false = box13229_15_gram15_left := by decide +kernel

private def box13229_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram15_run0 0 0 3 10 (-71039552325206) true).map Grid.toRows)
private def box13229_15_gram15_right : Option (Grid 12) := box13229_15_gram15_rightRows.map Grid.ofRows
private theorem box13229_15_gram15_right_eq : splitChild? row13229Orientation.signs box13229_15_gram15_run0 0 0 3 10 (-71039552325206) true = box13229_15_gram15_right := by decide +kernel

private def box13229_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram15_left.bind (run row13229Orientation.signs 1 0xa083))).map Grid.toRows)
private def box13229_15_gram16_run0 : Option (Grid 12) := box13229_15_gram16_run0Rows.map Grid.ofRows
private theorem box13229_15_gram16_run0_eq : (box13229_15_gram15_left.bind (run row13229Orientation.signs 1 0xa083)) = box13229_15_gram16_run0 := by decide +kernel

private theorem box13229_15_gram16_run : box13229_15_gram15_left.bind (run row13229Orientation.signs 1 0xa083) = box13229_15_gram16_run0 :=
  box13229_15_gram16_run0_eq

private def box13229_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram16_run0 0 0 3 4 (68516921194913) false).map Grid.toRows)
private def box13229_15_gram16_left : Option (Grid 12) := box13229_15_gram16_leftRows.map Grid.ofRows
private theorem box13229_15_gram16_left_eq : splitChild? row13229Orientation.signs box13229_15_gram16_run0 0 0 3 4 (68516921194913) false = box13229_15_gram16_left := by decide +kernel

private def box13229_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram16_run0 0 0 3 4 (68516921194913) true).map Grid.toRows)
private def box13229_15_gram16_right : Option (Grid 12) := box13229_15_gram16_rightRows.map Grid.ofRows
private theorem box13229_15_gram16_right_eq : splitChild? row13229Orientation.signs box13229_15_gram16_run0 0 0 3 4 (68516921194913) true = box13229_15_gram16_right := by decide +kernel

private def box13229_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram16_left.bind (run row13229Orientation.signs 1 0x6394))).map Grid.toRows)
private def box13229_15_gram17_run0 : Option (Grid 12) := box13229_15_gram17_run0Rows.map Grid.ofRows
private theorem box13229_15_gram17_run0_eq : (box13229_15_gram16_left.bind (run row13229Orientation.signs 1 0x6394)) = box13229_15_gram17_run0 := by decide +kernel

private theorem box13229_15_gram17_run : box13229_15_gram16_left.bind (run row13229Orientation.signs 1 0x6394) = box13229_15_gram17_run0 :=
  box13229_15_gram17_run0_eq

private def box13229_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram17_run0 0 0 3 10 (-91621142511008) false).map Grid.toRows)
private def box13229_15_gram17_left : Option (Grid 12) := box13229_15_gram17_leftRows.map Grid.ofRows
private theorem box13229_15_gram17_left_eq : splitChild? row13229Orientation.signs box13229_15_gram17_run0 0 0 3 10 (-91621142511008) false = box13229_15_gram17_left := by decide +kernel

private def box13229_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram17_run0 0 0 3 10 (-91621142511008) true).map Grid.toRows)
private def box13229_15_gram17_right : Option (Grid 12) := box13229_15_gram17_rightRows.map Grid.ofRows
private theorem box13229_15_gram17_right_eq : splitChild? row13229Orientation.signs box13229_15_gram17_run0 0 0 3 10 (-91621142511008) true = box13229_15_gram17_right := by decide +kernel

private def box13229_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram17_left.bind (run row13229Orientation.signs 2 0x63a4a083))).map Grid.toRows)
private def box13229_15_gram18_run0 : Option (Grid 12) := box13229_15_gram18_run0Rows.map Grid.ofRows
private theorem box13229_15_gram18_run0_eq : (box13229_15_gram17_left.bind (run row13229Orientation.signs 2 0x63a4a083)) = box13229_15_gram18_run0 := by decide +kernel

private theorem box13229_15_gram18_run : box13229_15_gram17_left.bind (run row13229Orientation.signs 2 0x63a4a083) = box13229_15_gram18_run0 :=
  box13229_15_gram18_run0_eq

private def box13229_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram18_run0 0 0 3 4 (49196646574257) false).map Grid.toRows)
private def box13229_15_gram18_left : Option (Grid 12) := box13229_15_gram18_leftRows.map Grid.ofRows
private theorem box13229_15_gram18_left_eq : splitChild? row13229Orientation.signs box13229_15_gram18_run0 0 0 3 4 (49196646574257) false = box13229_15_gram18_left := by decide +kernel

private def box13229_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram18_run0 0 0 3 4 (49196646574257) true).map Grid.toRows)
private def box13229_15_gram18_right : Option (Grid 12) := box13229_15_gram18_rightRows.map Grid.ofRows
private theorem box13229_15_gram18_right_eq : splitChild? row13229Orientation.signs box13229_15_gram18_run0 0 0 3 4 (49196646574257) true = box13229_15_gram18_right := by decide +kernel

private def box13229_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram18_left.bind (run row13229Orientation.signs 8 0x74a6619476a39143421093a463a44031))).map Grid.toRows)
private def box13229_15_gram19_run0 : Option (Grid 12) := box13229_15_gram19_run0Rows.map Grid.ofRows
private theorem box13229_15_gram19_run0_eq : (box13229_15_gram18_left.bind (run row13229Orientation.signs 8 0x74a6619476a39143421093a463a44031)) = box13229_15_gram19_run0 := by decide +kernel

private theorem box13229_15_gram19_run : box13229_15_gram18_left.bind (run row13229Orientation.signs 8 0x74a6619476a39143421093a463a44031) = box13229_15_gram19_run0 :=
  box13229_15_gram19_run0_eq

private def box13229_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram19_run0 0 0 3 10 (-101911937603909) false).map Grid.toRows)
private def box13229_15_gram19_left : Option (Grid 12) := box13229_15_gram19_leftRows.map Grid.ofRows
private theorem box13229_15_gram19_left_eq : splitChild? row13229Orientation.signs box13229_15_gram19_run0 0 0 3 10 (-101911937603909) false = box13229_15_gram19_left := by decide +kernel

private def box13229_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram19_run0 0 0 3 10 (-101911937603909) true).map Grid.toRows)
private def box13229_15_gram19_right : Option (Grid 12) := box13229_15_gram19_rightRows.map Grid.ofRows
private theorem box13229_15_gram19_right_eq : splitChild? row13229Orientation.signs box13229_15_gram19_run0 0 0 3 10 (-101911937603909) true = box13229_15_gram19_right := by decide +kernel

private def box13229_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram19_left.bind (run row13229Orientation.signs 11 0x42633240426332a0a26332a0b3a763a4ba43a043a031))).map Grid.toRows)
private def box13229_15_gram20_run0 : Option (Grid 12) := box13229_15_gram20_run0Rows.map Grid.ofRows
private theorem box13229_15_gram20_run0_eq : (box13229_15_gram19_left.bind (run row13229Orientation.signs 11 0x42633240426332a0a26332a0b3a763a4ba43a043a031)) = box13229_15_gram20_run0 := by decide +kernel

private theorem box13229_15_gram20_run : box13229_15_gram19_left.bind (run row13229Orientation.signs 11 0x42633240426332a0a26332a0b3a763a4ba43a043a031) = box13229_15_gram20_run0 :=
  box13229_15_gram20_run0_eq

private def box13229_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram20_run0 0 0 3 4 (39536509263929) false).map Grid.toRows)
private def box13229_15_gram20_left : Option (Grid 12) := box13229_15_gram20_leftRows.map Grid.ofRows
private theorem box13229_15_gram20_left_eq : splitChild? row13229Orientation.signs box13229_15_gram20_run0 0 0 3 4 (39536509263929) false = box13229_15_gram20_left := by decide +kernel

private def box13229_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram20_run0 0 0 3 4 (39536509263929) true).map Grid.toRows)
private def box13229_15_gram20_right : Option (Grid 12) := box13229_15_gram20_rightRows.map Grid.ofRows
private theorem box13229_15_gram20_right_eq : splitChild? row13229Orientation.signs box13229_15_gram20_run0 0 0 3 4 (39536509263929) true = box13229_15_gram20_right := by decide +kernel

private def box13229_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram20_left.bind (run row13229Orientation.signs 32 0x4320321021a8329892b682b5b285b9a4b8a4ba6442b3a2634263b643b24392438243b852b6328231214021303210b3a782b5b8a4ba6481a34263b843b243b632324021402130b3a7a194916484934263ba43b643b2436132324021402130b3a793a463a44263ba4340313240))).map Grid.toRows)
private def box13229_15_gram21_run0 : Option (Grid 12) := box13229_15_gram21_run0Rows.map Grid.ofRows
private theorem box13229_15_gram21_run0_eq : (box13229_15_gram20_left.bind (run row13229Orientation.signs 32 0x4320321021a8329892b682b5b285b9a4b8a4ba6442b3a2634263b643b24392438243b852b6328231214021303210b3a782b5b8a4ba6481a34263b843b243b632324021402130b3a7a194916484934263ba43b643b2436132324021402130b3a793a463a44263ba4340313240)) = box13229_15_gram21_run0 := by decide +kernel

private def box13229_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram21_run0.bind (run row13229Orientation.signs 22 0x4320321021a8329892b682b5b285b9a4b8a4ba6442b3a2634263b643b24392438243b852b632823121402130))).map Grid.toRows)
private def box13229_15_gram21_run32 : Option (Grid 12) := box13229_15_gram21_run32Rows.map Grid.ofRows
private theorem box13229_15_gram21_run32_eq : (box13229_15_gram21_run0.bind (run row13229Orientation.signs 22 0x4320321021a8329892b682b5b285b9a4b8a4ba6442b3a2634263b643b24392438243b852b632823121402130)) = box13229_15_gram21_run32 := by decide +kernel

private theorem box13229_15_gram21_run : box13229_15_gram20_left.bind (run row13229Orientation.signs 54 0x4320321021a8329892b682b5b285b9a4b8a4ba6442b3a2634263b643b24392438243b852b6328231214021303210b3a782b5b8a4ba6481a34263b843b243b632324021402130b3a7a194916484934263ba43b643b2436132324021402130b3a793a463a44263ba4340313240) = box13229_15_gram21_run32 :=
  run_from_eq row13229Orientation.signs 32 22 0x4320321021a8329892b682b5b285b9a4b8a4ba6442b3a2634263b643b24392438243b852b6328231214021303210b3a782b5b8a4ba6481a34263b843b243b632324021402130b3a7a194916484934263ba43b643b2436132324021402130b3a793a463a44263ba4340313240 box13229_15_gram21_run0_eq (box13229_15_gram21_run32_eq)

def box13229_15_gram21 : Tree 12 := .close 54 0x4320321021a8329892b682b5b285b9a4b8a4ba6442b3a2634263b643b24392438243b852b6328231214021303210b3a782b5b8a4ba6481a34263b843b243b632324021402130b3a7a194916484934263ba43b643b2436132324021402130b3a793a463a44263ba4340313240
private theorem box13229_15_gram21_checked : box13229_15_gram21.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box13229_15_gram21_run (by decide +kernel)

private def box13229_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram20_right.bind (run row13229Orientation.signs 5 0x43204263324140312130))).map Grid.toRows)
private def box13229_15_gram22_run0 : Option (Grid 12) := box13229_15_gram22_run0Rows.map Grid.ofRows
private theorem box13229_15_gram22_run0_eq : (box13229_15_gram20_right.bind (run row13229Orientation.signs 5 0x43204263324140312130)) = box13229_15_gram22_run0 := by decide +kernel

private theorem box13229_15_gram22_run : box13229_15_gram20_right.bind (run row13229Orientation.signs 5 0x43204263324140312130) = box13229_15_gram22_run0 :=
  box13229_15_gram22_run0_eq

def box13229_15_gram22 : Tree 12 := .close 5 0x43204263324140312130
private theorem box13229_15_gram22_checked : box13229_15_gram22.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box13229_15_gram22_run (by decide +kernel)

def box13229_15_gram20 : Tree 12 := .split 11 0x42633240426332a0a26332a0b3a763a4ba43a043a031 3 4 (39536509263929) box13229_15_gram21 box13229_15_gram22
private theorem box13229_15_gram20_checked : box13229_15_gram20.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram19_left = true :=
  Tree.checkToFrom_split_eq box13229_15_gram20_run box13229_15_gram20_left_eq box13229_15_gram20_right_eq box13229_15_gram21_checked box13229_15_gram22_checked

private def box13229_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram19_right.bind (run row13229Orientation.signs 15 0x216321303210216332402130426332404263614332a093a463a4a043a031))).map Grid.toRows)
private def box13229_15_gram23_run0 : Option (Grid 12) := box13229_15_gram23_run0Rows.map Grid.ofRows
private theorem box13229_15_gram23_run0_eq : (box13229_15_gram19_right.bind (run row13229Orientation.signs 15 0x216321303210216332402130426332404263614332a093a463a4a043a031)) = box13229_15_gram23_run0 := by decide +kernel

private theorem box13229_15_gram23_run : box13229_15_gram19_right.bind (run row13229Orientation.signs 15 0x216321303210216332402130426332404263614332a093a463a4a043a031) = box13229_15_gram23_run0 :=
  box13229_15_gram23_run0_eq

private def box13229_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram23_run0 0 0 3 4 (39536509263929) false).map Grid.toRows)
private def box13229_15_gram23_left : Option (Grid 12) := box13229_15_gram23_leftRows.map Grid.ofRows
private theorem box13229_15_gram23_left_eq : splitChild? row13229Orientation.signs box13229_15_gram23_run0 0 0 3 4 (39536509263929) false = box13229_15_gram23_left := by decide +kernel

private def box13229_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram23_run0 0 0 3 4 (39536509263929) true).map Grid.toRows)
private def box13229_15_gram23_right : Option (Grid 12) := box13229_15_gram23_rightRows.map Grid.ofRows
private theorem box13229_15_gram23_right_eq : splitChild? row13229Orientation.signs box13229_15_gram23_run0 0 0 3 4 (39536509263929) true = box13229_15_gram23_right := by decide +kernel

private def box13229_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram23_left.bind (run row13229Orientation.signs 32 0xb085b8a4ba64b0625062b632843265b03210b09782b5b285b9a470a342632163ba43b843b643b2438243a0436582b0425042b6326032402121303210b3a782b5b8a4849342632163ba43b6438643b24390436043324021303210b3a797a493a463a4ba74906474a38493548342632163ba4340313210))).map Grid.toRows)
private def box13229_15_gram24_run0 : Option (Grid 12) := box13229_15_gram24_run0Rows.map Grid.ofRows
private theorem box13229_15_gram24_run0_eq : (box13229_15_gram23_left.bind (run row13229Orientation.signs 32 0xb085b8a4ba64b0625062b632843265b03210b09782b5b285b9a470a342632163ba43b843b643b2438243a0436582b0425042b6326032402121303210b3a782b5b8a4849342632163ba43b6438643b24390436043324021303210b3a797a493a463a4ba74906474a38493548342632163ba4340313210)) = box13229_15_gram24_run0 := by decide +kernel

private def box13229_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram24_run0.bind (run row13229Orientation.signs 27 0xb085b8a4ba64b0625062b632843265b03210b09782b5b285b9a470a342632163ba43b843b643b2438243a0436582b0425042b6326032))).map Grid.toRows)
private def box13229_15_gram24_run32 : Option (Grid 12) := box13229_15_gram24_run32Rows.map Grid.ofRows
private theorem box13229_15_gram24_run32_eq : (box13229_15_gram24_run0.bind (run row13229Orientation.signs 27 0xb085b8a4ba64b0625062b632843265b03210b09782b5b285b9a470a342632163ba43b843b643b2438243a0436582b0425042b6326032)) = box13229_15_gram24_run32 := by decide +kernel

private theorem box13229_15_gram24_run : box13229_15_gram23_left.bind (run row13229Orientation.signs 59 0xb085b8a4ba64b0625062b632843265b03210b09782b5b285b9a470a342632163ba43b843b643b2438243a0436582b0425042b6326032402121303210b3a782b5b8a4849342632163ba43b6438643b24390436043324021303210b3a797a493a463a4ba74906474a38493548342632163ba4340313210) = box13229_15_gram24_run32 :=
  run_from_eq row13229Orientation.signs 32 27 0xb085b8a4ba64b0625062b632843265b03210b09782b5b285b9a470a342632163ba43b843b643b2438243a0436582b0425042b6326032402121303210b3a782b5b8a4849342632163ba43b6438643b24390436043324021303210b3a797a493a463a4ba74906474a38493548342632163ba4340313210 box13229_15_gram24_run0_eq (box13229_15_gram24_run32_eq)

def box13229_15_gram24 : Tree 12 := .close 59 0xb085b8a4ba64b0625062b632843265b03210b09782b5b285b9a470a342632163ba43b843b643b2438243a0436582b0425042b6326032402121303210b3a782b5b8a4849342632163ba43b6438643b24390436043324021303210b3a797a493a463a4ba74906474a38493548342632163ba4340313210
private theorem box13229_15_gram24_checked : box13229_15_gram24.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram23_left = true :=
  Tree.checkToFrom_close_eq box13229_15_gram24_run (by decide +kernel)

private def box13229_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram23_right.bind (run row13229Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box13229_15_gram25_run0 : Option (Grid 12) := box13229_15_gram25_run0Rows.map Grid.ofRows
private theorem box13229_15_gram25_run0_eq : (box13229_15_gram23_right.bind (run row13229Orientation.signs 2 0x43204031)) = box13229_15_gram25_run0 := by decide +kernel

private theorem box13229_15_gram25_run : box13229_15_gram23_right.bind (run row13229Orientation.signs 2 0x43204031) = box13229_15_gram25_run0 :=
  box13229_15_gram25_run0_eq

def box13229_15_gram25 : Tree 12 := .close 2 0x43204031
private theorem box13229_15_gram25_checked : box13229_15_gram25.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box13229_15_gram25_run (by decide +kernel)

def box13229_15_gram23 : Tree 12 := .split 15 0x216321303210216332402130426332404263614332a093a463a4a043a031 3 4 (39536509263929) box13229_15_gram24 box13229_15_gram25
private theorem box13229_15_gram23_checked : box13229_15_gram23.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box13229_15_gram23_run box13229_15_gram23_left_eq box13229_15_gram23_right_eq box13229_15_gram24_checked box13229_15_gram25_checked

def box13229_15_gram19 : Tree 12 := .split 8 0x74a6619476a39143421093a463a44031 3 10 (-101911937603909) box13229_15_gram20 box13229_15_gram23
private theorem box13229_15_gram19_checked : box13229_15_gram19.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box13229_15_gram19_run box13229_15_gram19_left_eq box13229_15_gram19_right_eq box13229_15_gram20_checked box13229_15_gram23_checked

private def box13229_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram18_right.bind (run row13229Orientation.signs 8 0x6430632060436032634063a460434031))).map Grid.toRows)
private def box13229_15_gram26_run0 : Option (Grid 12) := box13229_15_gram26_run0Rows.map Grid.ofRows
private theorem box13229_15_gram26_run0_eq : (box13229_15_gram18_right.bind (run row13229Orientation.signs 8 0x6430632060436032634063a460434031)) = box13229_15_gram26_run0 := by decide +kernel

private theorem box13229_15_gram26_run : box13229_15_gram18_right.bind (run row13229Orientation.signs 8 0x6430632060436032634063a460434031) = box13229_15_gram26_run0 :=
  box13229_15_gram26_run0_eq

def box13229_15_gram26 : Tree 12 := .close 8 0x6430632060436032634063a460434031
private theorem box13229_15_gram26_checked : box13229_15_gram26.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box13229_15_gram26_run (by decide +kernel)

def box13229_15_gram18 : Tree 12 := .split 2 0x63a4a083 3 4 (49196646574257) box13229_15_gram19 box13229_15_gram26
private theorem box13229_15_gram18_checked : box13229_15_gram18.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box13229_15_gram18_run box13229_15_gram18_left_eq box13229_15_gram18_right_eq box13229_15_gram19_checked box13229_15_gram26_checked

private def box13229_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram17_right.bind (run row13229Orientation.signs 2 0x93a4a031))).map Grid.toRows)
private def box13229_15_gram27_run0 : Option (Grid 12) := box13229_15_gram27_run0Rows.map Grid.ofRows
private theorem box13229_15_gram27_run0_eq : (box13229_15_gram17_right.bind (run row13229Orientation.signs 2 0x93a4a031)) = box13229_15_gram27_run0 := by decide +kernel

private theorem box13229_15_gram27_run : box13229_15_gram17_right.bind (run row13229Orientation.signs 2 0x93a4a031) = box13229_15_gram27_run0 :=
  box13229_15_gram27_run0_eq

private def box13229_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram27_run0 0 0 3 4 (49196646574257) false).map Grid.toRows)
private def box13229_15_gram27_left : Option (Grid 12) := box13229_15_gram27_leftRows.map Grid.ofRows
private theorem box13229_15_gram27_left_eq : splitChild? row13229Orientation.signs box13229_15_gram27_run0 0 0 3 4 (49196646574257) false = box13229_15_gram27_left := by decide +kernel

private def box13229_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram27_run0 0 0 3 4 (49196646574257) true).map Grid.toRows)
private def box13229_15_gram27_right : Option (Grid 12) := box13229_15_gram27_rightRows.map Grid.ofRows
private theorem box13229_15_gram27_right_eq : splitChild? row13229Orientation.signs box13229_15_gram27_run0 0 0 3 4 (49196646574257) true = box13229_15_gram27_right := by decide +kernel

private def box13229_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram27_left.bind (run row13229Orientation.signs 13 0x213032a07463a031a194916476a3614363a461949143a0434031))).map Grid.toRows)
private def box13229_15_gram28_run0 : Option (Grid 12) := box13229_15_gram28_run0Rows.map Grid.ofRows
private theorem box13229_15_gram28_run0_eq : (box13229_15_gram27_left.bind (run row13229Orientation.signs 13 0x213032a07463a031a194916476a3614363a461949143a0434031)) = box13229_15_gram28_run0 := by decide +kernel

private theorem box13229_15_gram28_run : box13229_15_gram27_left.bind (run row13229Orientation.signs 13 0x213032a07463a031a194916476a3614363a461949143a0434031) = box13229_15_gram28_run0 :=
  box13229_15_gram28_run0_eq

private def box13229_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram28_run0 0 0 3 10 (-81330347418107) false).map Grid.toRows)
private def box13229_15_gram28_left : Option (Grid 12) := box13229_15_gram28_leftRows.map Grid.ofRows
private theorem box13229_15_gram28_left_eq : splitChild? row13229Orientation.signs box13229_15_gram28_run0 0 0 3 10 (-81330347418107) false = box13229_15_gram28_left := by decide +kernel

private def box13229_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram28_run0 0 0 3 10 (-81330347418107) true).map Grid.toRows)
private def box13229_15_gram28_right : Option (Grid 12) := box13229_15_gram28_rightRows.map Grid.ofRows
private theorem box13229_15_gram28_right_eq : splitChild? row13229Orientation.signs box13229_15_gram28_run0 0 0 3 10 (-81330347418107) true = box13229_15_gram28_right := by decide +kernel

private def box13229_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram28_left.bind (run row13229Orientation.signs 32 0x42b7b28574a372a3a263426363a2a231823163214321b89021303210b297b097906472a381a321a3a2634263b04260329041a231603163214021723021303210a1949264916421a370a3a263426363212130321021a3a263613221303210b2632163b643324021303210b3a721a3a2634263ba4332a0429663a4a043a031))).map Grid.toRows)
private def box13229_15_gram29_run0 : Option (Grid 12) := box13229_15_gram29_run0Rows.map Grid.ofRows
private theorem box13229_15_gram29_run0_eq : (box13229_15_gram28_left.bind (run row13229Orientation.signs 32 0x42b7b28574a372a3a263426363a2a231823163214321b89021303210b297b097906472a381a321a3a2634263b04260329041a231603163214021723021303210a1949264916421a370a3a263426363212130321021a3a263613221303210b2632163b643324021303210b3a721a3a2634263ba4332a0429663a4a043a031)) = box13229_15_gram29_run0 := by decide +kernel

private def box13229_15_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram29_run0.bind (run row13229Orientation.signs 31 0x42b7b28574a372a3a263426363a2a231823163214321b89021303210b297b097906472a381a321a3a2634263b04260329041a23160316321402172302130))).map Grid.toRows)
private def box13229_15_gram29_run32 : Option (Grid 12) := box13229_15_gram29_run32Rows.map Grid.ofRows
private theorem box13229_15_gram29_run32_eq : (box13229_15_gram29_run0.bind (run row13229Orientation.signs 31 0x42b7b28574a372a3a263426363a2a231823163214321b89021303210b297b097906472a381a321a3a2634263b04260329041a23160316321402172302130)) = box13229_15_gram29_run32 := by decide +kernel

private theorem box13229_15_gram29_run : box13229_15_gram28_left.bind (run row13229Orientation.signs 63 0x42b7b28574a372a3a263426363a2a231823163214321b89021303210b297b097906472a381a321a3a2634263b04260329041a231603163214021723021303210a1949264916421a370a3a263426363212130321021a3a263613221303210b2632163b643324021303210b3a721a3a2634263ba4332a0429663a4a043a031) = box13229_15_gram29_run32 :=
  run_from_eq row13229Orientation.signs 32 31 0x42b7b28574a372a3a263426363a2a231823163214321b89021303210b297b097906472a381a321a3a2634263b04260329041a231603163214021723021303210a1949264916421a370a3a263426363212130321021a3a263613221303210b2632163b643324021303210b3a721a3a2634263ba4332a0429663a4a043a031 box13229_15_gram29_run0_eq (box13229_15_gram29_run32_eq)

def box13229_15_gram29 : Tree 12 := .close 63 0x42b7b28574a372a3a263426363a2a231823163214321b89021303210b297b097906472a381a321a3a2634263b04260329041a231603163214021723021303210a1949264916421a370a3a263426363212130321021a3a263613221303210b2632163b643324021303210b3a721a3a2634263ba4332a0429663a4a043a031
private theorem box13229_15_gram29_checked : box13229_15_gram29.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box13229_15_gram29_run (by decide +kernel)

private def box13229_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram28_right.bind (run row13229Orientation.signs 32 0xa36232a1a261a2316321213061203210a194916421a3a2636132603121306120321021a3a2636043603232a0a23021303210a296927697a476a463a474a372a321a3a2637263a043a031a230))).map Grid.toRows)
private def box13229_15_gram30_run0 : Option (Grid 12) := box13229_15_gram30_run0Rows.map Grid.ofRows
private theorem box13229_15_gram30_run0_eq : (box13229_15_gram28_right.bind (run row13229Orientation.signs 32 0xa36232a1a261a2316321213061203210a194916421a3a2636132603121306120321021a3a2636043603232a0a23021303210a296927697a476a463a474a372a321a3a2637263a043a031a230)) = box13229_15_gram30_run0 := by decide +kernel

private def box13229_15_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram30_run0.bind (run row13229Orientation.signs 6 0xa36232a1a261a23163212130))).map Grid.toRows)
private def box13229_15_gram30_run32 : Option (Grid 12) := box13229_15_gram30_run32Rows.map Grid.ofRows
private theorem box13229_15_gram30_run32_eq : (box13229_15_gram30_run0.bind (run row13229Orientation.signs 6 0xa36232a1a261a23163212130)) = box13229_15_gram30_run32 := by decide +kernel

private theorem box13229_15_gram30_run : box13229_15_gram28_right.bind (run row13229Orientation.signs 38 0xa36232a1a261a2316321213061203210a194916421a3a2636132603121306120321021a3a2636043603232a0a23021303210a296927697a476a463a474a372a321a3a2637263a043a031a230) = box13229_15_gram30_run32 :=
  run_from_eq row13229Orientation.signs 32 6 0xa36232a1a261a2316321213061203210a194916421a3a2636132603121306120321021a3a2636043603232a0a23021303210a296927697a476a463a474a372a321a3a2637263a043a031a230 box13229_15_gram30_run0_eq (box13229_15_gram30_run32_eq)

def box13229_15_gram30 : Tree 12 := .close 38 0xa36232a1a261a2316321213061203210a194916421a3a2636132603121306120321021a3a2636043603232a0a23021303210a296927697a476a463a474a372a321a3a2637263a043a031a230
private theorem box13229_15_gram30_checked : box13229_15_gram30.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram28_right = true :=
  Tree.checkToFrom_close_eq box13229_15_gram30_run (by decide +kernel)

def box13229_15_gram28 : Tree 12 := .split 13 0x213032a07463a031a194916476a3614363a461949143a0434031 3 10 (-81330347418107) box13229_15_gram29 box13229_15_gram30
private theorem box13229_15_gram28_checked : box13229_15_gram28.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram27_left = true :=
  Tree.checkToFrom_split_eq box13229_15_gram28_run box13229_15_gram28_left_eq box13229_15_gram28_right_eq box13229_15_gram29_checked box13229_15_gram30_checked

private def box13229_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram27_right.bind (run row13229Orientation.signs 11 0x432042a992a642a632a6a26332a0a23063a4a0434031))).map Grid.toRows)
private def box13229_15_gram31_run0 : Option (Grid 12) := box13229_15_gram31_run0Rows.map Grid.ofRows
private theorem box13229_15_gram31_run0_eq : (box13229_15_gram27_right.bind (run row13229Orientation.signs 11 0x432042a992a642a632a6a26332a0a23063a4a0434031)) = box13229_15_gram31_run0 := by decide +kernel

private theorem box13229_15_gram31_run : box13229_15_gram27_right.bind (run row13229Orientation.signs 11 0x432042a992a642a632a6a26332a0a23063a4a0434031) = box13229_15_gram31_run0 :=
  box13229_15_gram31_run0_eq

def box13229_15_gram31 : Tree 12 := .close 11 0x432042a992a642a632a6a26332a0a23063a4a0434031
private theorem box13229_15_gram31_checked : box13229_15_gram31.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box13229_15_gram31_run (by decide +kernel)

def box13229_15_gram27 : Tree 12 := .split 2 0x93a4a031 3 4 (49196646574257) box13229_15_gram28 box13229_15_gram31
private theorem box13229_15_gram27_checked : box13229_15_gram27.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box13229_15_gram27_run box13229_15_gram27_left_eq box13229_15_gram27_right_eq box13229_15_gram28_checked box13229_15_gram31_checked

def box13229_15_gram17 : Tree 12 := .split 1 0x6394 3 10 (-91621142511008) box13229_15_gram18 box13229_15_gram27
private theorem box13229_15_gram17_checked : box13229_15_gram17.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box13229_15_gram17_run box13229_15_gram17_left_eq box13229_15_gram17_right_eq box13229_15_gram18_checked box13229_15_gram27_checked

private def box13229_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram16_right.bind (run row13229Orientation.signs 5 0xb3a763a46394ba434031))).map Grid.toRows)
private def box13229_15_gram32_run0 : Option (Grid 12) := box13229_15_gram32_run0Rows.map Grid.ofRows
private theorem box13229_15_gram32_run0_eq : (box13229_15_gram16_right.bind (run row13229Orientation.signs 5 0xb3a763a46394ba434031)) = box13229_15_gram32_run0 := by decide +kernel

private theorem box13229_15_gram32_run : box13229_15_gram16_right.bind (run row13229Orientation.signs 5 0xb3a763a46394ba434031) = box13229_15_gram32_run0 :=
  box13229_15_gram32_run0_eq

private def box13229_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram32_run0 0 0 3 10 (-91621142511008) false).map Grid.toRows)
private def box13229_15_gram32_left : Option (Grid 12) := box13229_15_gram32_leftRows.map Grid.ofRows
private theorem box13229_15_gram32_left_eq : splitChild? row13229Orientation.signs box13229_15_gram32_run0 0 0 3 10 (-91621142511008) false = box13229_15_gram32_left := by decide +kernel

private def box13229_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram32_run0 0 0 3 10 (-91621142511008) true).map Grid.toRows)
private def box13229_15_gram32_right : Option (Grid 12) := box13229_15_gram32_rightRows.map Grid.ofRows
private theorem box13229_15_gram32_right_eq : splitChild? row13229Orientation.signs box13229_15_gram32_run0 0 0 3 10 (-91621142511008) true = box13229_15_gram32_right := by decide +kernel

private def box13229_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram32_left.bind (run row13229Orientation.signs 9 0x60a3a0b4b073b043b3a763a470a3ba43a031))).map Grid.toRows)
private def box13229_15_gram33_run0 : Option (Grid 12) := box13229_15_gram33_run0Rows.map Grid.ofRows
private theorem box13229_15_gram33_run0_eq : (box13229_15_gram32_left.bind (run row13229Orientation.signs 9 0x60a3a0b4b073b043b3a763a470a3ba43a031)) = box13229_15_gram33_run0 := by decide +kernel

private theorem box13229_15_gram33_run : box13229_15_gram32_left.bind (run row13229Orientation.signs 9 0x60a3a0b4b073b043b3a763a470a3ba43a031) = box13229_15_gram33_run0 :=
  box13229_15_gram33_run0_eq

private def box13229_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram33_run0 0 0 3 4 (87837195815569) false).map Grid.toRows)
private def box13229_15_gram33_left : Option (Grid 12) := box13229_15_gram33_leftRows.map Grid.ofRows
private theorem box13229_15_gram33_left_eq : splitChild? row13229Orientation.signs box13229_15_gram33_run0 0 0 3 4 (87837195815569) false = box13229_15_gram33_left := by decide +kernel

private def box13229_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram33_run0 0 0 3 4 (87837195815569) true).map Grid.toRows)
private def box13229_15_gram33_right : Option (Grid 12) := box13229_15_gram33_rightRows.map Grid.ofRows
private theorem box13229_15_gram33_right_eq : splitChild? row13229Orientation.signs box13229_15_gram33_run0 0 0 3 4 (87837195815569) true = box13229_15_gram33_right := by decide +kernel

private def box13229_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram33_left.bind (run row13229Orientation.signs 4 0x6340639460434031))).map Grid.toRows)
private def box13229_15_gram34_run0 : Option (Grid 12) := box13229_15_gram34_run0Rows.map Grid.ofRows
private theorem box13229_15_gram34_run0_eq : (box13229_15_gram33_left.bind (run row13229Orientation.signs 4 0x6340639460434031)) = box13229_15_gram34_run0 := by decide +kernel

private theorem box13229_15_gram34_run : box13229_15_gram33_left.bind (run row13229Orientation.signs 4 0x6340639460434031) = box13229_15_gram34_run0 :=
  box13229_15_gram34_run0_eq

def box13229_15_gram34 : Tree 12 := .close 4 0x6340639460434031
private theorem box13229_15_gram34_checked : box13229_15_gram34.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram33_left = true :=
  Tree.checkToFrom_close_eq box13229_15_gram34_run (by decide +kernel)

private def box13229_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram33_right.bind (run row13229Orientation.signs 13 0xb63063b9b3a760b4b9a4b6a493a463a4b064ba43b643b0434031))).map Grid.toRows)
private def box13229_15_gram35_run0 : Option (Grid 12) := box13229_15_gram35_run0Rows.map Grid.ofRows
private theorem box13229_15_gram35_run0_eq : (box13229_15_gram33_right.bind (run row13229Orientation.signs 13 0xb63063b9b3a760b4b9a4b6a493a463a4b064ba43b643b0434031)) = box13229_15_gram35_run0 := by decide +kernel

private theorem box13229_15_gram35_run : box13229_15_gram33_right.bind (run row13229Orientation.signs 13 0xb63063b9b3a760b4b9a4b6a493a463a4b064ba43b643b0434031) = box13229_15_gram35_run0 :=
  box13229_15_gram35_run0_eq

def box13229_15_gram35 : Tree 12 := .close 13 0xb63063b9b3a760b4b9a4b6a493a463a4b064ba43b643b0434031
private theorem box13229_15_gram35_checked : box13229_15_gram35.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram33_right = true :=
  Tree.checkToFrom_close_eq box13229_15_gram35_run (by decide +kernel)

def box13229_15_gram33 : Tree 12 := .split 9 0x60a3a0b4b073b043b3a763a470a3ba43a031 3 4 (87837195815569) box13229_15_gram34 box13229_15_gram35
private theorem box13229_15_gram33_checked : box13229_15_gram33.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram32_left = true :=
  Tree.checkToFrom_split_eq box13229_15_gram33_run box13229_15_gram33_left_eq box13229_15_gram33_right_eq box13229_15_gram34_checked box13229_15_gram35_checked

private def box13229_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram32_right.bind (run row13229Orientation.signs 4 0x213032a060a3a031))).map Grid.toRows)
private def box13229_15_gram36_run0 : Option (Grid 12) := box13229_15_gram36_run0Rows.map Grid.ofRows
private theorem box13229_15_gram36_run0_eq : (box13229_15_gram32_right.bind (run row13229Orientation.signs 4 0x213032a060a3a031)) = box13229_15_gram36_run0 := by decide +kernel

private theorem box13229_15_gram36_run : box13229_15_gram32_right.bind (run row13229Orientation.signs 4 0x213032a060a3a031) = box13229_15_gram36_run0 :=
  box13229_15_gram36_run0_eq

private def box13229_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram36_run0 0 0 3 4 (87837195815569) false).map Grid.toRows)
private def box13229_15_gram36_left : Option (Grid 12) := box13229_15_gram36_leftRows.map Grid.ofRows
private theorem box13229_15_gram36_left_eq : splitChild? row13229Orientation.signs box13229_15_gram36_run0 0 0 3 4 (87837195815569) false = box13229_15_gram36_left := by decide +kernel

private def box13229_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_15_gram36_run0 0 0 3 4 (87837195815569) true).map Grid.toRows)
private def box13229_15_gram36_right : Option (Grid 12) := box13229_15_gram36_rightRows.map Grid.ofRows
private theorem box13229_15_gram36_right_eq : splitChild? row13229Orientation.signs box13229_15_gram36_run0 0 0 3 4 (87837195815569) true = box13229_15_gram36_right := by decide +kernel

private def box13229_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram36_left.bind (run row13229Orientation.signs 5 0x40636032634063a44031))).map Grid.toRows)
private def box13229_15_gram37_run0 : Option (Grid 12) := box13229_15_gram37_run0Rows.map Grid.ofRows
private theorem box13229_15_gram37_run0_eq : (box13229_15_gram36_left.bind (run row13229Orientation.signs 5 0x40636032634063a44031)) = box13229_15_gram37_run0 := by decide +kernel

private theorem box13229_15_gram37_run : box13229_15_gram36_left.bind (run row13229Orientation.signs 5 0x40636032634063a44031) = box13229_15_gram37_run0 :=
  box13229_15_gram37_run0_eq

def box13229_15_gram37 : Tree 12 := .close 5 0x40636032634063a44031
private theorem box13229_15_gram37_checked : box13229_15_gram37.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram36_left = true :=
  Tree.checkToFrom_close_eq box13229_15_gram37_run (by decide +kernel)

private def box13229_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram36_right.bind (run row13229Orientation.signs 25 0xa29692a442b3b263a263b643423163a03240a230a064604342313240213042b360a332404210b3a763a4639442b3ba434031))).map Grid.toRows)
private def box13229_15_gram38_run0 : Option (Grid 12) := box13229_15_gram38_run0Rows.map Grid.ofRows
private theorem box13229_15_gram38_run0_eq : (box13229_15_gram36_right.bind (run row13229Orientation.signs 25 0xa29692a442b3b263a263b643423163a03240a230a064604342313240213042b360a332404210b3a763a4639442b3ba434031)) = box13229_15_gram38_run0 := by decide +kernel

private theorem box13229_15_gram38_run : box13229_15_gram36_right.bind (run row13229Orientation.signs 25 0xa29692a442b3b263a263b643423163a03240a230a064604342313240213042b360a332404210b3a763a4639442b3ba434031) = box13229_15_gram38_run0 :=
  box13229_15_gram38_run0_eq

def box13229_15_gram38 : Tree 12 := .close 25 0xa29692a442b3b263a263b643423163a03240a230a064604342313240213042b360a332404210b3a763a4639442b3ba434031
private theorem box13229_15_gram38_checked : box13229_15_gram38.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram36_right = true :=
  Tree.checkToFrom_close_eq box13229_15_gram38_run (by decide +kernel)

def box13229_15_gram36 : Tree 12 := .split 4 0x213032a060a3a031 3 4 (87837195815569) box13229_15_gram37 box13229_15_gram38
private theorem box13229_15_gram36_checked : box13229_15_gram36.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram32_right = true :=
  Tree.checkToFrom_split_eq box13229_15_gram36_run box13229_15_gram36_left_eq box13229_15_gram36_right_eq box13229_15_gram37_checked box13229_15_gram38_checked

def box13229_15_gram32 : Tree 12 := .split 5 0xb3a763a46394ba434031 3 10 (-91621142511008) box13229_15_gram33 box13229_15_gram36
private theorem box13229_15_gram32_checked : box13229_15_gram32.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box13229_15_gram32_run box13229_15_gram32_left_eq box13229_15_gram32_right_eq box13229_15_gram33_checked box13229_15_gram36_checked

def box13229_15_gram16 : Tree 12 := .split 1 0xa083 3 4 (68516921194913) box13229_15_gram17 box13229_15_gram32
private theorem box13229_15_gram16_checked : box13229_15_gram16.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram15_left = true :=
  Tree.checkToFrom_split_eq box13229_15_gram16_run box13229_15_gram16_left_eq box13229_15_gram16_right_eq box13229_15_gram17_checked box13229_15_gram32_checked

private def box13229_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram15_right.bind (run row13229Orientation.signs 32 0x632121303210639821a6a29693a461a46194936463a291a28692a13282a1a231a32143212130321082a942a992a6a29663a421a3a23143212130321042a992a6a296639421a393a2a23143212130321042a992a6a29621a332a12130321092a6a29621a3324042a992a6a296429692a6a230a031a08181a3))).map Grid.toRows)
private def box13229_15_gram39_run0 : Option (Grid 12) := box13229_15_gram39_run0Rows.map Grid.ofRows
private theorem box13229_15_gram39_run0_eq : (box13229_15_gram15_right.bind (run row13229Orientation.signs 32 0x632121303210639821a6a29693a461a46194936463a291a28692a13282a1a231a32143212130321082a942a992a6a29663a421a3a23143212130321042a992a6a296639421a393a2a23143212130321042a992a6a29621a332a12130321092a6a29621a3324042a992a6a296429692a6a230a031a08181a3)) = box13229_15_gram39_run0 := by decide +kernel

private def box13229_15_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram39_run0.bind (run row13229Orientation.signs 28 0x632121303210639821a6a29693a461a46194936463a291a28692a13282a1a231a32143212130321082a942a992a6a29663a421a3a2314321))).map Grid.toRows)
private def box13229_15_gram39_run32 : Option (Grid 12) := box13229_15_gram39_run32Rows.map Grid.ofRows
private theorem box13229_15_gram39_run32_eq : (box13229_15_gram39_run0.bind (run row13229Orientation.signs 28 0x632121303210639821a6a29693a461a46194936463a291a28692a13282a1a231a32143212130321082a942a992a6a29663a421a3a2314321)) = box13229_15_gram39_run32 := by decide +kernel

private theorem box13229_15_gram39_run : box13229_15_gram15_right.bind (run row13229Orientation.signs 60 0x632121303210639821a6a29693a461a46194936463a291a28692a13282a1a231a32143212130321082a942a992a6a29663a421a3a23143212130321042a992a6a296639421a393a2a23143212130321042a992a6a29621a332a12130321092a6a29621a3324042a992a6a296429692a6a230a031a08181a3) = box13229_15_gram39_run32 :=
  run_from_eq row13229Orientation.signs 32 28 0x632121303210639821a6a29693a461a46194936463a291a28692a13282a1a231a32143212130321082a942a992a6a29663a421a3a23143212130321042a992a6a296639421a393a2a23143212130321042a992a6a29621a332a12130321092a6a29621a3324042a992a6a296429692a6a230a031a08181a3 box13229_15_gram39_run0_eq (box13229_15_gram39_run32_eq)

def box13229_15_gram39 : Tree 12 := .close 60 0x632121303210639821a6a29693a461a46194936463a291a28692a13282a1a231a32143212130321082a942a992a6a29663a421a3a23143212130321042a992a6a296639421a393a2a23143212130321042a992a6a29621a332a12130321092a6a29621a3324042a992a6a296429692a6a230a031a08181a3
private theorem box13229_15_gram39_checked : box13229_15_gram39.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box13229_15_gram39_run (by decide +kernel)

def box13229_15_gram15 : Tree 12 := .split 1 0x4031 3 10 (-71039552325206) box13229_15_gram16 box13229_15_gram39
private theorem box13229_15_gram15_checked : box13229_15_gram15.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box13229_15_gram15_run box13229_15_gram15_left_eq box13229_15_gram15_right_eq box13229_15_gram16_checked box13229_15_gram39_checked

private def box13229_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_15_gram14_right.bind (run row13229Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13229_15_gram40_run0 : Option (Grid 12) := box13229_15_gram40_run0Rows.map Grid.ofRows
private theorem box13229_15_gram40_run0_eq : (box13229_15_gram14_right.bind (run row13229Orientation.signs 1 0x3041)) = box13229_15_gram40_run0 := by decide +kernel

private theorem box13229_15_gram40_run : box13229_15_gram14_right.bind (run row13229Orientation.signs 1 0x3041) = box13229_15_gram40_run0 :=
  box13229_15_gram40_run0_eq

def box13229_15_gram40 : Tree 12 := .close 1 0x3041
private theorem box13229_15_gram40_checked : box13229_15_gram40.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box13229_15_gram40_run (by decide +kernel)

def box13229_15_gram14 : Tree 12 := .split 0 0x0 3 4 (107157470436225) box13229_15_gram15 box13229_15_gram40
private theorem box13229_15_gram14_checked : box13229_15_gram14.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box13229_15_gram14_run box13229_15_gram14_left_eq box13229_15_gram14_right_eq box13229_15_gram15_checked box13229_15_gram40_checked

def box13229_15_gram0 : Tree 12 := .split 10 0xa296321092a6a29692a6a29661a4b694a0832130 3 10 (-112202732696810) box13229_15_gram1 box13229_15_gram14
private theorem box13229_15_gram0_checked : box13229_15_gram0.checkToFrom row13229Orientation.signs (fun _ => false) box13229_15_start = true :=
  Tree.checkToFrom_split_eq box13229_15_gram0_run box13229_15_gram0_left_eq box13229_15_gram0_right_eq box13229_15_gram1_checked box13229_15_gram14_checked

def box13229_15 : CoherenceTree 12 := .box box13229_15_gram0

theorem box13229_15_checked : box13229_15.withAngles row13229Pattern row13229Orientation.signs row13229Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13229Pattern) (s := row13229Orientation.signs) (cuts := row13229Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box13229_15_gram0)
    box13229_15_start_eq box13229_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
