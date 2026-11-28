module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22827 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22827_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22827Pattern row22827Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box22827_12_start : Option (Grid 12) := box22827_12_startRows.map Grid.ofRows
private theorem box22827_12_start_eq : (some (angleStart row22827Pattern row22827Cuts (208959985835573, 209329421742506))) = box22827_12_start := by decide +kernel

private def box22827_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_12_start.bind (run row22827Orientation.signs 17 0xb3752153543164902130321064b9b3a9b096b17521842153a3827382438273513280))).map Grid.toRows)
private def box22827_12_gram0_run0 : Option (Grid 12) := box22827_12_gram0_run0Rows.map Grid.ofRows
private theorem box22827_12_gram0_run0_eq : (box22827_12_start.bind (run row22827Orientation.signs 17 0xb3752153543164902130321064b9b3a9b096b17521842153a3827382438273513280)) = box22827_12_gram0_run0 := by decide +kernel

private theorem box22827_12_gram0_run : box22827_12_start.bind (run row22827Orientation.signs 17 0xb3752153543164902130321064b9b3a9b096b17521842153a3827382438273513280) = box22827_12_gram0_run0 :=
  box22827_12_gram0_run0_eq

private def box22827_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_12_gram0_run0 0 0 6 10 (97364599343441) false).map Grid.toRows)
private def box22827_12_gram0_left : Option (Grid 12) := box22827_12_gram0_leftRows.map Grid.ofRows
private theorem box22827_12_gram0_left_eq : splitChild? row22827Orientation.signs box22827_12_gram0_run0 0 0 6 10 (97364599343441) false = box22827_12_gram0_left := by decide +kernel

private def box22827_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_12_gram0_run0 0 0 6 10 (97364599343441) true).map Grid.toRows)
private def box22827_12_gram0_right : Option (Grid 12) := box22827_12_gram0_rightRows.map Grid.ofRows
private theorem box22827_12_gram0_right_eq : splitChild? row22827Orientation.signs box22827_12_gram0_run0 0 0 6 10 (97364599343441) true = box22827_12_gram0_right := by decide +kernel

private def box22827_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_12_gram0_left.bind (run row22827Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box22827_12_gram1_run0 : Option (Grid 12) := box22827_12_gram1_run0Rows.map Grid.ofRows
private theorem box22827_12_gram1_run0_eq : (box22827_12_gram0_left.bind (run row22827Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210)) = box22827_12_gram1_run0 := by decide +kernel

private theorem box22827_12_gram1_run : box22827_12_gram0_left.bind (run row22827Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210) = box22827_12_gram1_run0 :=
  box22827_12_gram1_run0_eq

private def box22827_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_12_gram1_run0 0 0 6 10 (63071480801075) false).map Grid.toRows)
private def box22827_12_gram1_left : Option (Grid 12) := box22827_12_gram1_leftRows.map Grid.ofRows
private theorem box22827_12_gram1_left_eq : splitChild? row22827Orientation.signs box22827_12_gram1_run0 0 0 6 10 (63071480801075) false = box22827_12_gram1_left := by decide +kernel

private def box22827_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_12_gram1_run0 0 0 6 10 (63071480801075) true).map Grid.toRows)
private def box22827_12_gram1_right : Option (Grid 12) := box22827_12_gram1_rightRows.map Grid.ofRows
private theorem box22827_12_gram1_right_eq : splitChild? row22827Orientation.signs box22827_12_gram1_run0 0 0 6 10 (63071480801075) true = box22827_12_gram1_right := by decide +kernel

private def box22827_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_12_gram1_left.bind (run row22827Orientation.signs 1 0xb8a6))).map Grid.toRows)
private def box22827_12_gram2_run0 : Option (Grid 12) := box22827_12_gram2_run0Rows.map Grid.ofRows
private theorem box22827_12_gram2_run0_eq : (box22827_12_gram1_left.bind (run row22827Orientation.signs 1 0xb8a6)) = box22827_12_gram2_run0 := by decide +kernel

private theorem box22827_12_gram2_run : box22827_12_gram1_left.bind (run row22827Orientation.signs 1 0xb8a6) = box22827_12_gram2_run0 :=
  box22827_12_gram2_run0_eq

def box22827_12_gram2 : Tree 12 := .close 1 0xb8a6
private theorem box22827_12_gram2_checked : box22827_12_gram2.checkToFrom row22827Orientation.signs (fun _ => false) box22827_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box22827_12_gram2_run (by decide +kernel)

private def box22827_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_12_gram1_right.bind (run row22827Orientation.signs 1 0x63a8))).map Grid.toRows)
private def box22827_12_gram3_run0 : Option (Grid 12) := box22827_12_gram3_run0Rows.map Grid.ofRows
private theorem box22827_12_gram3_run0_eq : (box22827_12_gram1_right.bind (run row22827Orientation.signs 1 0x63a8)) = box22827_12_gram3_run0 := by decide +kernel

private theorem box22827_12_gram3_run : box22827_12_gram1_right.bind (run row22827Orientation.signs 1 0x63a8) = box22827_12_gram3_run0 :=
  box22827_12_gram3_run0_eq

private def box22827_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_12_gram3_run0 0 0 4 6 (-62506491315678) false).map Grid.toRows)
private def box22827_12_gram3_left : Option (Grid 12) := box22827_12_gram3_leftRows.map Grid.ofRows
private theorem box22827_12_gram3_left_eq : splitChild? row22827Orientation.signs box22827_12_gram3_run0 0 0 4 6 (-62506491315678) false = box22827_12_gram3_left := by decide +kernel

private def box22827_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_12_gram3_run0 0 0 4 6 (-62506491315678) true).map Grid.toRows)
private def box22827_12_gram3_right : Option (Grid 12) := box22827_12_gram3_rightRows.map Grid.ofRows
private theorem box22827_12_gram3_right_eq : splitChild? row22827Orientation.signs box22827_12_gram3_run0 0 0 4 6 (-62506491315678) true = box22827_12_gram3_right := by decide +kernel

private theorem box22827_12_gram4_run : box22827_12_gram3_left.bind (run row22827Orientation.signs 0 0x0) = box22827_12_gram3_left :=
  run_from_zero row22827Orientation.signs 0 box22827_12_gram3_left

private def box22827_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_12_gram3_left 0 0 6 10 (80218040072258) false).map Grid.toRows)
private def box22827_12_gram4_left : Option (Grid 12) := box22827_12_gram4_leftRows.map Grid.ofRows
private theorem box22827_12_gram4_left_eq : splitChild? row22827Orientation.signs box22827_12_gram3_left 0 0 6 10 (80218040072258) false = box22827_12_gram4_left := by decide +kernel

private def box22827_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_12_gram3_left 0 0 6 10 (80218040072258) true).map Grid.toRows)
private def box22827_12_gram4_right : Option (Grid 12) := box22827_12_gram4_rightRows.map Grid.ofRows
private theorem box22827_12_gram4_right_eq : splitChild? row22827Orientation.signs box22827_12_gram3_left 0 0 6 10 (80218040072258) true = box22827_12_gram4_right := by decide +kernel

private def box22827_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_12_gram4_left.bind (run row22827Orientation.signs 3 0xb3a8b8a698a6))).map Grid.toRows)
private def box22827_12_gram5_run0 : Option (Grid 12) := box22827_12_gram5_run0Rows.map Grid.ofRows
private theorem box22827_12_gram5_run0_eq : (box22827_12_gram4_left.bind (run row22827Orientation.signs 3 0xb3a8b8a698a6)) = box22827_12_gram5_run0 := by decide +kernel

private theorem box22827_12_gram5_run : box22827_12_gram4_left.bind (run row22827Orientation.signs 3 0xb3a8b8a698a6) = box22827_12_gram5_run0 :=
  box22827_12_gram5_run0_eq

private def box22827_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_12_gram5_run0 0 0 4 6 (-79370555844162) false).map Grid.toRows)
private def box22827_12_gram5_left : Option (Grid 12) := box22827_12_gram5_leftRows.map Grid.ofRows
private theorem box22827_12_gram5_left_eq : splitChild? row22827Orientation.signs box22827_12_gram5_run0 0 0 4 6 (-79370555844162) false = box22827_12_gram5_left := by decide +kernel

private def box22827_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_12_gram5_run0 0 0 4 6 (-79370555844162) true).map Grid.toRows)
private def box22827_12_gram5_right : Option (Grid 12) := box22827_12_gram5_rightRows.map Grid.ofRows
private theorem box22827_12_gram5_right_eq : splitChild? row22827Orientation.signs box22827_12_gram5_run0 0 0 4 6 (-79370555844162) true = box22827_12_gram5_right := by decide +kernel

private def box22827_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_12_gram5_left.bind (run row22827Orientation.signs 12 0x70647062764264904260427676a460946490409660949064))).map Grid.toRows)
private def box22827_12_gram6_run0 : Option (Grid 12) := box22827_12_gram6_run0Rows.map Grid.ofRows
private theorem box22827_12_gram6_run0_eq : (box22827_12_gram5_left.bind (run row22827Orientation.signs 12 0x70647062764264904260427676a460946490409660949064)) = box22827_12_gram6_run0 := by decide +kernel

private theorem box22827_12_gram6_run : box22827_12_gram5_left.bind (run row22827Orientation.signs 12 0x70647062764264904260427676a460946490409660949064) = box22827_12_gram6_run0 :=
  box22827_12_gram6_run0_eq

def box22827_12_gram6 : Tree 12 := .close 12 0x70647062764264904260427676a460946490409660949064
private theorem box22827_12_gram6_checked : box22827_12_gram6.checkToFrom row22827Orientation.signs (fun _ => false) box22827_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box22827_12_gram6_run (by decide +kernel)

private def box22827_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_12_gram5_right.bind (run row22827Orientation.signs 32 0x63a9a3b863b8b38787b587a573a5a385b37585937532321073b9a5b8b3a895b785b7a3862185b3758593215375323210a5b973b963b9b3a895b785b7a5b6a3862185b37521538532753285718761954173b963b9b3a885b7a386b3757194916481937532548185715471876173b963b9b3a885b7b9869186b375619471648193a3b973b985b698a6b98691866194918461849864976498ba84ba65b787a6b4a6b48676a4a964))).map Grid.toRows)
private def box22827_12_gram7_run0 : Option (Grid 12) := box22827_12_gram7_run0Rows.map Grid.ofRows
private theorem box22827_12_gram7_run0_eq : (box22827_12_gram5_right.bind (run row22827Orientation.signs 32 0x63a9a3b863b8b38787b587a573a5a385b37585937532321073b9a5b8b3a895b785b7a3862185b3758593215375323210a5b973b963b9b3a895b785b7a5b6a3862185b37521538532753285718761954173b963b9b3a885b7a386b3757194916481937532548185715471876173b963b9b3a885b7b9869186b375619471648193a3b973b985b698a6b98691866194918461849864976498ba84ba65b787a6b4a6b48676a4a964)) = box22827_12_gram7_run0 := by decide +kernel

private def box22827_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_12_gram7_run0.bind (run row22827Orientation.signs 32 0x63a9a3b863b8b38787b587a573a5a385b37585937532321073b9a5b8b3a895b785b7a3862185b3758593215375323210a5b973b963b9b3a895b785b7a5b6a3862185b37521538532753285718761954173b963b9b3a885b7a386b37571949164819375325481))).map Grid.toRows)
private def box22827_12_gram7_run32 : Option (Grid 12) := box22827_12_gram7_run32Rows.map Grid.ofRows
private theorem box22827_12_gram7_run32_eq : (box22827_12_gram7_run0.bind (run row22827Orientation.signs 32 0x63a9a3b863b8b38787b587a573a5a385b37585937532321073b9a5b8b3a895b785b7a3862185b3758593215375323210a5b973b963b9b3a895b785b7a5b6a3862185b37521538532753285718761954173b963b9b3a885b7a386b37571949164819375325481)) = box22827_12_gram7_run32 := by decide +kernel

private def box22827_12_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_12_gram7_run32.bind (run row22827Orientation.signs 19 0x63a9a3b863b8b38787b587a573a5a385b37585937532321073b9a5b8b3a895b785b7a3862185))).map Grid.toRows)
private def box22827_12_gram7_run64 : Option (Grid 12) := box22827_12_gram7_run64Rows.map Grid.ofRows
private theorem box22827_12_gram7_run64_eq : (box22827_12_gram7_run32.bind (run row22827Orientation.signs 19 0x63a9a3b863b8b38787b587a573a5a385b37585937532321073b9a5b8b3a895b785b7a3862185)) = box22827_12_gram7_run64 := by decide +kernel

private theorem box22827_12_gram7_run : box22827_12_gram5_right.bind (run row22827Orientation.signs 83 0x63a9a3b863b8b38787b587a573a5a385b37585937532321073b9a5b8b3a895b785b7a3862185b3758593215375323210a5b973b963b9b3a895b785b7a5b6a3862185b37521538532753285718761954173b963b9b3a885b7a386b3757194916481937532548185715471876173b963b9b3a885b7b9869186b375619471648193a3b973b985b698a6b98691866194918461849864976498ba84ba65b787a6b4a6b48676a4a964) = box22827_12_gram7_run64 :=
  run_from_eq row22827Orientation.signs 32 51 0x63a9a3b863b8b38787b587a573a5a385b37585937532321073b9a5b8b3a895b785b7a3862185b3758593215375323210a5b973b963b9b3a895b785b7a5b6a3862185b37521538532753285718761954173b963b9b3a885b7a386b3757194916481937532548185715471876173b963b9b3a885b7b9869186b375619471648193a3b973b985b698a6b98691866194918461849864976498ba84ba65b787a6b4a6b48676a4a964 box22827_12_gram7_run0_eq (run_from_eq row22827Orientation.signs 32 19 0x63a9a3b863b8b38787b587a573a5a385b37585937532321073b9a5b8b3a895b785b7a3862185b3758593215375323210a5b973b963b9b3a895b785b7a5b6a3862185b37521538532753285718761954173b963b9b3a885b7a386b37571949164819375325481 box22827_12_gram7_run32_eq (box22827_12_gram7_run64_eq))

def box22827_12_gram7 : Tree 12 := .close 83 0x63a9a3b863b8b38787b587a573a5a385b37585937532321073b9a5b8b3a895b785b7a3862185b3758593215375323210a5b973b963b9b3a895b785b7a5b6a3862185b37521538532753285718761954173b963b9b3a885b7a386b3757194916481937532548185715471876173b963b9b3a885b7b9869186b375619471648193a3b973b985b698a6b98691866194918461849864976498ba84ba65b787a6b4a6b48676a4a964
private theorem box22827_12_gram7_checked : box22827_12_gram7.checkToFrom row22827Orientation.signs (fun _ => false) box22827_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box22827_12_gram7_run (by decide +kernel)

def box22827_12_gram5 : Tree 12 := .split 3 0xb3a8b8a698a6 4 6 (-79370555844162) box22827_12_gram6 box22827_12_gram7
private theorem box22827_12_gram5_checked : box22827_12_gram5.checkToFrom row22827Orientation.signs (fun _ => false) box22827_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box22827_12_gram5_run box22827_12_gram5_left_eq box22827_12_gram5_right_eq box22827_12_gram6_checked box22827_12_gram7_checked

private def box22827_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_12_gram4_right.bind (run row22827Orientation.signs 26 0x73b9b3756572753273b9b0a9b096b986b37573b9b3a891b798a6a396976492834382983263a8b8a698a692a642a676a4a064a062))).map Grid.toRows)
private def box22827_12_gram8_run0 : Option (Grid 12) := box22827_12_gram8_run0Rows.map Grid.ofRows
private theorem box22827_12_gram8_run0_eq : (box22827_12_gram4_right.bind (run row22827Orientation.signs 26 0x73b9b3756572753273b9b0a9b096b986b37573b9b3a891b798a6a396976492834382983263a8b8a698a692a642a676a4a064a062)) = box22827_12_gram8_run0 := by decide +kernel

private theorem box22827_12_gram8_run : box22827_12_gram4_right.bind (run row22827Orientation.signs 26 0x73b9b3756572753273b9b0a9b096b986b37573b9b3a891b798a6a396976492834382983263a8b8a698a692a642a676a4a064a062) = box22827_12_gram8_run0 :=
  box22827_12_gram8_run0_eq

private def box22827_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_12_gram8_run0 0 0 4 6 (-79370555844162) false).map Grid.toRows)
private def box22827_12_gram8_left : Option (Grid 12) := box22827_12_gram8_leftRows.map Grid.ofRows
private theorem box22827_12_gram8_left_eq : splitChild? row22827Orientation.signs box22827_12_gram8_run0 0 0 4 6 (-79370555844162) false = box22827_12_gram8_left := by decide +kernel

private def box22827_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_12_gram8_run0 0 0 4 6 (-79370555844162) true).map Grid.toRows)
private def box22827_12_gram8_right : Option (Grid 12) := box22827_12_gram8_rightRows.map Grid.ofRows
private theorem box22827_12_gram8_right_eq : splitChild? row22827Orientation.signs box22827_12_gram8_run0 0 0 4 6 (-79370555844162) true = box22827_12_gram8_right := by decide +kernel

private def box22827_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_12_gram8_left.bind (run row22827Orientation.signs 25 0xa0b6b0a6b0956094a0649064b0519541543164904390542095b742a64096b18691866194609461849764906497b395627532))).map Grid.toRows)
private def box22827_12_gram9_run0 : Option (Grid 12) := box22827_12_gram9_run0Rows.map Grid.ofRows
private theorem box22827_12_gram9_run0_eq : (box22827_12_gram8_left.bind (run row22827Orientation.signs 25 0xa0b6b0a6b0956094a0649064b0519541543164904390542095b742a64096b18691866194609461849764906497b395627532)) = box22827_12_gram9_run0 := by decide +kernel

private theorem box22827_12_gram9_run : box22827_12_gram8_left.bind (run row22827Orientation.signs 25 0xa0b6b0a6b0956094a0649064b0519541543164904390542095b742a64096b18691866194609461849764906497b395627532) = box22827_12_gram9_run0 :=
  box22827_12_gram9_run0_eq

def box22827_12_gram9 : Tree 12 := .close 25 0xa0b6b0a6b0956094a0649064b0519541543164904390542095b742a64096b18691866194609461849764906497b395627532
private theorem box22827_12_gram9_checked : box22827_12_gram9.checkToFrom row22827Orientation.signs (fun _ => false) box22827_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box22827_12_gram9_run (by decide +kernel)

private def box22827_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_12_gram8_right.bind (run row22827Orientation.signs 21 0x63b8b3a863a8a3b6b375b893753273b963b9b98673b5b3759764753273b998a6b37576a4a96497647532))).map Grid.toRows)
private def box22827_12_gram10_run0 : Option (Grid 12) := box22827_12_gram10_run0Rows.map Grid.ofRows
private theorem box22827_12_gram10_run0_eq : (box22827_12_gram8_right.bind (run row22827Orientation.signs 21 0x63b8b3a863a8a3b6b375b893753273b963b9b98673b5b3759764753273b998a6b37576a4a96497647532)) = box22827_12_gram10_run0 := by decide +kernel

private theorem box22827_12_gram10_run : box22827_12_gram8_right.bind (run row22827Orientation.signs 21 0x63b8b3a863a8a3b6b375b893753273b963b9b98673b5b3759764753273b998a6b37576a4a96497647532) = box22827_12_gram10_run0 :=
  box22827_12_gram10_run0_eq

def box22827_12_gram10 : Tree 12 := .close 21 0x63b8b3a863a8a3b6b375b893753273b963b9b98673b5b3759764753273b998a6b37576a4a96497647532
private theorem box22827_12_gram10_checked : box22827_12_gram10.checkToFrom row22827Orientation.signs (fun _ => false) box22827_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box22827_12_gram10_run (by decide +kernel)

def box22827_12_gram8 : Tree 12 := .split 26 0x73b9b3756572753273b9b0a9b096b986b37573b9b3a891b798a6a396976492834382983263a8b8a698a692a642a676a4a064a062 4 6 (-79370555844162) box22827_12_gram9 box22827_12_gram10
private theorem box22827_12_gram8_checked : box22827_12_gram8.checkToFrom row22827Orientation.signs (fun _ => false) box22827_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box22827_12_gram8_run box22827_12_gram8_left_eq box22827_12_gram8_right_eq box22827_12_gram9_checked box22827_12_gram10_checked

def box22827_12_gram4 : Tree 12 := .split 0 0x0 6 10 (80218040072258) box22827_12_gram5 box22827_12_gram8
private theorem box22827_12_gram4_checked : box22827_12_gram4.checkToFrom row22827Orientation.signs (fun _ => false) box22827_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box22827_12_gram4_run box22827_12_gram4_left_eq box22827_12_gram4_right_eq box22827_12_gram5_checked box22827_12_gram8_checked

private def box22827_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_12_gram3_right.bind (run row22827Orientation.signs 1 0x6194))).map Grid.toRows)
private def box22827_12_gram11_run0 : Option (Grid 12) := box22827_12_gram11_run0Rows.map Grid.ofRows
private theorem box22827_12_gram11_run0_eq : (box22827_12_gram3_right.bind (run row22827Orientation.signs 1 0x6194)) = box22827_12_gram11_run0 := by decide +kernel

private theorem box22827_12_gram11_run : box22827_12_gram3_right.bind (run row22827Orientation.signs 1 0x6194) = box22827_12_gram11_run0 :=
  box22827_12_gram11_run0_eq

private def box22827_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_12_gram11_run0 0 0 6 10 (80218040072258) false).map Grid.toRows)
private def box22827_12_gram11_left : Option (Grid 12) := box22827_12_gram11_leftRows.map Grid.ofRows
private theorem box22827_12_gram11_left_eq : splitChild? row22827Orientation.signs box22827_12_gram11_run0 0 0 6 10 (80218040072258) false = box22827_12_gram11_left := by decide +kernel

private def box22827_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_12_gram11_run0 0 0 6 10 (80218040072258) true).map Grid.toRows)
private def box22827_12_gram11_right : Option (Grid 12) := box22827_12_gram11_rightRows.map Grid.ofRows
private theorem box22827_12_gram11_right_eq : splitChild? row22827Orientation.signs box22827_12_gram11_run0 0 0 6 10 (80218040072258) true = box22827_12_gram11_right := by decide +kernel

private def box22827_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_12_gram11_left.bind (run row22827Orientation.signs 5 0x85b665b7b8a6b2a676a4))).map Grid.toRows)
private def box22827_12_gram12_run0 : Option (Grid 12) := box22827_12_gram12_run0Rows.map Grid.ofRows
private theorem box22827_12_gram12_run0_eq : (box22827_12_gram11_left.bind (run row22827Orientation.signs 5 0x85b665b7b8a6b2a676a4)) = box22827_12_gram12_run0 := by decide +kernel

private theorem box22827_12_gram12_run : box22827_12_gram11_left.bind (run row22827Orientation.signs 5 0x85b665b7b8a6b2a676a4) = box22827_12_gram12_run0 :=
  box22827_12_gram12_run0_eq

private def box22827_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_12_gram12_run0 0 0 4 6 (-45642426787194) false).map Grid.toRows)
private def box22827_12_gram12_left : Option (Grid 12) := box22827_12_gram12_leftRows.map Grid.ofRows
private theorem box22827_12_gram12_left_eq : splitChild? row22827Orientation.signs box22827_12_gram12_run0 0 0 4 6 (-45642426787194) false = box22827_12_gram12_left := by decide +kernel

private def box22827_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_12_gram12_run0 0 0 4 6 (-45642426787194) true).map Grid.toRows)
private def box22827_12_gram12_right : Option (Grid 12) := box22827_12_gram12_rightRows.map Grid.ofRows
private theorem box22827_12_gram12_right_eq : splitChild? row22827Orientation.signs box22827_12_gram12_run0 0 0 4 6 (-45642426787194) true = box22827_12_gram12_right := by decide +kernel

private def box22827_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_12_gram12_left.bind (run row22827Orientation.signs 7 0x918498a698baa9749764b48676a4))).map Grid.toRows)
private def box22827_12_gram13_run0 : Option (Grid 12) := box22827_12_gram13_run0Rows.map Grid.ofRows
private theorem box22827_12_gram13_run0_eq : (box22827_12_gram12_left.bind (run row22827Orientation.signs 7 0x918498a698baa9749764b48676a4)) = box22827_12_gram13_run0 := by decide +kernel

private theorem box22827_12_gram13_run : box22827_12_gram12_left.bind (run row22827Orientation.signs 7 0x918498a698baa9749764b48676a4) = box22827_12_gram13_run0 :=
  box22827_12_gram13_run0_eq

private def box22827_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_12_gram13_run0 0 0 6 10 (71644760436666) false).map Grid.toRows)
private def box22827_12_gram13_left : Option (Grid 12) := box22827_12_gram13_leftRows.map Grid.ofRows
private theorem box22827_12_gram13_left_eq : splitChild? row22827Orientation.signs box22827_12_gram13_run0 0 0 6 10 (71644760436666) false = box22827_12_gram13_left := by decide +kernel

private def box22827_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_12_gram13_run0 0 0 6 10 (71644760436666) true).map Grid.toRows)
private def box22827_12_gram13_right : Option (Grid 12) := box22827_12_gram13_rightRows.map Grid.ofRows
private theorem box22827_12_gram13_right_eq : splitChild? row22827Orientation.signs box22827_12_gram13_run0 0 0 6 10 (71644760436666) true = box22827_12_gram13_right := by decide +kernel

private def box22827_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_12_gram13_left.bind (run row22827Orientation.signs 1 0xb8a6))).map Grid.toRows)
private def box22827_12_gram14_run0 : Option (Grid 12) := box22827_12_gram14_run0Rows.map Grid.ofRows
private theorem box22827_12_gram14_run0_eq : (box22827_12_gram13_left.bind (run row22827Orientation.signs 1 0xb8a6)) = box22827_12_gram14_run0 := by decide +kernel

private theorem box22827_12_gram14_run : box22827_12_gram13_left.bind (run row22827Orientation.signs 1 0xb8a6) = box22827_12_gram14_run0 :=
  box22827_12_gram14_run0_eq

def box22827_12_gram14 : Tree 12 := .close 1 0xb8a6
private theorem box22827_12_gram14_checked : box22827_12_gram14.checkToFrom row22827Orientation.signs (fun _ => false) box22827_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box22827_12_gram14_run (by decide +kernel)

private def box22827_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_12_gram13_right.bind (run row22827Orientation.signs 22 0x2186218561848193825353828532857185b7b7a471949184976487648264819384ba98a6b4a6427676a4a964))).map Grid.toRows)
private def box22827_12_gram15_run0 : Option (Grid 12) := box22827_12_gram15_run0Rows.map Grid.ofRows
private theorem box22827_12_gram15_run0_eq : (box22827_12_gram13_right.bind (run row22827Orientation.signs 22 0x2186218561848193825353828532857185b7b7a471949184976487648264819384ba98a6b4a6427676a4a964)) = box22827_12_gram15_run0 := by decide +kernel

private theorem box22827_12_gram15_run : box22827_12_gram13_right.bind (run row22827Orientation.signs 22 0x2186218561848193825353828532857185b7b7a471949184976487648264819384ba98a6b4a6427676a4a964) = box22827_12_gram15_run0 :=
  box22827_12_gram15_run0_eq

def box22827_12_gram15 : Tree 12 := .close 22 0x2186218561848193825353828532857185b7b7a471949184976487648264819384ba98a6b4a6427676a4a964
private theorem box22827_12_gram15_checked : box22827_12_gram15.checkToFrom row22827Orientation.signs (fun _ => false) box22827_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box22827_12_gram15_run (by decide +kernel)

def box22827_12_gram13 : Tree 12 := .split 7 0x918498a698baa9749764b48676a4 6 10 (71644760436666) box22827_12_gram14 box22827_12_gram15
private theorem box22827_12_gram13_checked : box22827_12_gram13.checkToFrom row22827Orientation.signs (fun _ => false) box22827_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box22827_12_gram13_run box22827_12_gram13_left_eq box22827_12_gram13_right_eq box22827_12_gram14_checked box22827_12_gram15_checked

private def box22827_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_12_gram12_right.bind (run row22827Orientation.signs 32 0x835253413241213043baa3b832b885b753b75487b387b287428785b687b573b5b375b25375628532321065b865a8b3a8a38521535382853221303210a3b9a5b821535382853221303210a5b92153538295328510b986738573829562805280328510b3a885b7a5b698a6a396a97497648764926482648064928398ba84ba65b7b4a6b486427676a4a9649864))).map Grid.toRows)
private def box22827_12_gram16_run0 : Option (Grid 12) := box22827_12_gram16_run0Rows.map Grid.ofRows
private theorem box22827_12_gram16_run0_eq : (box22827_12_gram12_right.bind (run row22827Orientation.signs 32 0x835253413241213043baa3b832b885b753b75487b387b287428785b687b573b5b375b25375628532321065b865a8b3a8a38521535382853221303210a3b9a5b821535382853221303210a5b92153538295328510b986738573829562805280328510b3a885b7a5b698a6a396a97497648764926482648064928398ba84ba65b7b4a6b486427676a4a9649864)) = box22827_12_gram16_run0 := by decide +kernel

private def box22827_12_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_12_gram16_run0.bind (run row22827Orientation.signs 32 0x835253413241213043baa3b832b885b753b75487b387b287428785b687b573b5b375b25375628532321065b865a8b3a8a38521535382853221303210a3b9a5b821535382853221303210a5b9))).map Grid.toRows)
private def box22827_12_gram16_run32 : Option (Grid 12) := box22827_12_gram16_run32Rows.map Grid.ofRows
private theorem box22827_12_gram16_run32_eq : (box22827_12_gram16_run0.bind (run row22827Orientation.signs 32 0x835253413241213043baa3b832b885b753b75487b387b287428785b687b573b5b375b25375628532321065b865a8b3a8a38521535382853221303210a3b9a5b821535382853221303210a5b9)) = box22827_12_gram16_run32 := by decide +kernel

private def box22827_12_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_12_gram16_run32.bind (run row22827Orientation.signs 6 0x835253413241213043baa3b8))).map Grid.toRows)
private def box22827_12_gram16_run64 : Option (Grid 12) := box22827_12_gram16_run64Rows.map Grid.ofRows
private theorem box22827_12_gram16_run64_eq : (box22827_12_gram16_run32.bind (run row22827Orientation.signs 6 0x835253413241213043baa3b8)) = box22827_12_gram16_run64 := by decide +kernel

private theorem box22827_12_gram16_run : box22827_12_gram12_right.bind (run row22827Orientation.signs 70 0x835253413241213043baa3b832b885b753b75487b387b287428785b687b573b5b375b25375628532321065b865a8b3a8a38521535382853221303210a3b9a5b821535382853221303210a5b92153538295328510b986738573829562805280328510b3a885b7a5b698a6a396a97497648764926482648064928398ba84ba65b7b4a6b486427676a4a9649864) = box22827_12_gram16_run64 :=
  run_from_eq row22827Orientation.signs 32 38 0x835253413241213043baa3b832b885b753b75487b387b287428785b687b573b5b375b25375628532321065b865a8b3a8a38521535382853221303210a3b9a5b821535382853221303210a5b92153538295328510b986738573829562805280328510b3a885b7a5b698a6a396a97497648764926482648064928398ba84ba65b7b4a6b486427676a4a9649864 box22827_12_gram16_run0_eq (run_from_eq row22827Orientation.signs 32 6 0x835253413241213043baa3b832b885b753b75487b387b287428785b687b573b5b375b25375628532321065b865a8b3a8a38521535382853221303210a3b9a5b821535382853221303210a5b9 box22827_12_gram16_run32_eq (box22827_12_gram16_run64_eq))

def box22827_12_gram16 : Tree 12 := .close 70 0x835253413241213043baa3b832b885b753b75487b387b287428785b687b573b5b375b25375628532321065b865a8b3a8a38521535382853221303210a3b9a5b821535382853221303210a5b92153538295328510b986738573829562805280328510b3a885b7a5b698a6a396a97497648764926482648064928398ba84ba65b7b4a6b486427676a4a9649864
private theorem box22827_12_gram16_checked : box22827_12_gram16.checkToFrom row22827Orientation.signs (fun _ => false) box22827_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box22827_12_gram16_run (by decide +kernel)

def box22827_12_gram12 : Tree 12 := .split 5 0x85b665b7b8a6b2a676a4 4 6 (-45642426787194) box22827_12_gram13 box22827_12_gram16
private theorem box22827_12_gram12_checked : box22827_12_gram12.checkToFrom row22827Orientation.signs (fun _ => false) box22827_12_gram11_left = true :=
  Tree.checkToFrom_split_eq box22827_12_gram12_run box22827_12_gram12_left_eq box22827_12_gram12_right_eq box22827_12_gram13_checked box22827_12_gram16_checked

private def box22827_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_12_gram11_right.bind (run row22827Orientation.signs 5 0x92839832b8a698a692a6))).map Grid.toRows)
private def box22827_12_gram17_run0 : Option (Grid 12) := box22827_12_gram17_run0Rows.map Grid.ofRows
private theorem box22827_12_gram17_run0_eq : (box22827_12_gram11_right.bind (run row22827Orientation.signs 5 0x92839832b8a698a692a6)) = box22827_12_gram17_run0 := by decide +kernel

private theorem box22827_12_gram17_run : box22827_12_gram11_right.bind (run row22827Orientation.signs 5 0x92839832b8a698a692a6) = box22827_12_gram17_run0 :=
  box22827_12_gram17_run0_eq

private def box22827_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_12_gram17_run0 0 0 4 6 (-45642426787194) false).map Grid.toRows)
private def box22827_12_gram17_left : Option (Grid 12) := box22827_12_gram17_leftRows.map Grid.ofRows
private theorem box22827_12_gram17_left_eq : splitChild? row22827Orientation.signs box22827_12_gram17_run0 0 0 4 6 (-45642426787194) false = box22827_12_gram17_left := by decide +kernel

private def box22827_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_12_gram17_run0 0 0 4 6 (-45642426787194) true).map Grid.toRows)
private def box22827_12_gram17_right : Option (Grid 12) := box22827_12_gram17_rightRows.map Grid.ofRows
private theorem box22827_12_gram17_right_eq : splitChild? row22827Orientation.signs box22827_12_gram17_run0 0 0 4 6 (-45642426787194) true = box22827_12_gram17_right := by decide +kernel

private def box22827_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_12_gram17_left.bind (run row22827Orientation.signs 11 0x91849764876484ba63a965b798a6b4a6b48676a4a964))).map Grid.toRows)
private def box22827_12_gram18_run0 : Option (Grid 12) := box22827_12_gram18_run0Rows.map Grid.ofRows
private theorem box22827_12_gram18_run0_eq : (box22827_12_gram17_left.bind (run row22827Orientation.signs 11 0x91849764876484ba63a965b798a6b4a6b48676a4a964)) = box22827_12_gram18_run0 := by decide +kernel

private theorem box22827_12_gram18_run : box22827_12_gram17_left.bind (run row22827Orientation.signs 11 0x91849764876484ba63a965b798a6b4a6b48676a4a964) = box22827_12_gram18_run0 :=
  box22827_12_gram18_run0_eq

private def box22827_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_12_gram18_run0 0 0 6 10 (88791319707849) false).map Grid.toRows)
private def box22827_12_gram18_left : Option (Grid 12) := box22827_12_gram18_leftRows.map Grid.ofRows
private theorem box22827_12_gram18_left_eq : splitChild? row22827Orientation.signs box22827_12_gram18_run0 0 0 6 10 (88791319707849) false = box22827_12_gram18_left := by decide +kernel

private def box22827_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_12_gram18_run0 0 0 6 10 (88791319707849) true).map Grid.toRows)
private def box22827_12_gram18_right : Option (Grid 12) := box22827_12_gram18_rightRows.map Grid.ofRows
private theorem box22827_12_gram18_right_eq : splitChild? row22827Orientation.signs box22827_12_gram18_run0 0 0 6 10 (88791319707849) true = box22827_12_gram18_right := by decide +kernel

private def box22827_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_12_gram18_left.bind (run row22827Orientation.signs 25 0x32858593825353828532857195b785b78296b986b7a471949184976487648193956284ba85b6b8a698a6b4a692a676a4a964))).map Grid.toRows)
private def box22827_12_gram19_run0 : Option (Grid 12) := box22827_12_gram19_run0Rows.map Grid.ofRows
private theorem box22827_12_gram19_run0_eq : (box22827_12_gram18_left.bind (run row22827Orientation.signs 25 0x32858593825353828532857195b785b78296b986b7a471949184976487648193956284ba85b6b8a698a6b4a692a676a4a964)) = box22827_12_gram19_run0 := by decide +kernel

private theorem box22827_12_gram19_run : box22827_12_gram18_left.bind (run row22827Orientation.signs 25 0x32858593825353828532857195b785b78296b986b7a471949184976487648193956284ba85b6b8a698a6b4a692a676a4a964) = box22827_12_gram19_run0 :=
  box22827_12_gram19_run0_eq

def box22827_12_gram19 : Tree 12 := .close 25 0x32858593825353828532857195b785b78296b986b7a471949184976487648193956284ba85b6b8a698a6b4a692a676a4a964
private theorem box22827_12_gram19_checked : box22827_12_gram19.checkToFrom row22827Orientation.signs (fun _ => false) box22827_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box22827_12_gram19_run (by decide +kernel)

private def box22827_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_12_gram18_right.bind (run row22827Orientation.signs 27 0x32b932b892b792b6b2968296b98697b5b375b7a495839283b2539562953273b9b3a885b785b6b9a6b8a698a6b4a6b2a692a6a386a964))).map Grid.toRows)
private def box22827_12_gram20_run0 : Option (Grid 12) := box22827_12_gram20_run0Rows.map Grid.ofRows
private theorem box22827_12_gram20_run0_eq : (box22827_12_gram18_right.bind (run row22827Orientation.signs 27 0x32b932b892b792b6b2968296b98697b5b375b7a495839283b2539562953273b9b3a885b785b6b9a6b8a698a6b4a6b2a692a6a386a964)) = box22827_12_gram20_run0 := by decide +kernel

private theorem box22827_12_gram20_run : box22827_12_gram18_right.bind (run row22827Orientation.signs 27 0x32b932b892b792b6b2968296b98697b5b375b7a495839283b2539562953273b9b3a885b785b6b9a6b8a698a6b4a6b2a692a6a386a964) = box22827_12_gram20_run0 :=
  box22827_12_gram20_run0_eq

def box22827_12_gram20 : Tree 12 := .close 27 0x32b932b892b792b6b2968296b98697b5b375b7a495839283b2539562953273b9b3a885b785b6b9a6b8a698a6b4a6b2a692a6a386a964
private theorem box22827_12_gram20_checked : box22827_12_gram20.checkToFrom row22827Orientation.signs (fun _ => false) box22827_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box22827_12_gram20_run (by decide +kernel)

def box22827_12_gram18 : Tree 12 := .split 11 0x91849764876484ba63a965b798a6b4a6b48676a4a964 6 10 (88791319707849) box22827_12_gram19 box22827_12_gram20
private theorem box22827_12_gram18_checked : box22827_12_gram18.checkToFrom row22827Orientation.signs (fun _ => false) box22827_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box22827_12_gram18_run box22827_12_gram18_left_eq box22827_12_gram18_right_eq box22827_12_gram19_checked box22827_12_gram20_checked

private def box22827_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_12_gram17_right.bind (run row22827Orientation.signs 3 0x803265b7b486))).map Grid.toRows)
private def box22827_12_gram21_run0 : Option (Grid 12) := box22827_12_gram21_run0Rows.map Grid.ofRows
private theorem box22827_12_gram21_run0_eq : (box22827_12_gram17_right.bind (run row22827Orientation.signs 3 0x803265b7b486)) = box22827_12_gram21_run0 := by decide +kernel

private theorem box22827_12_gram21_run : box22827_12_gram17_right.bind (run row22827Orientation.signs 3 0x803265b7b486) = box22827_12_gram21_run0 :=
  box22827_12_gram21_run0_eq

private def box22827_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_12_gram21_run0 0 0 6 10 (88791319707849) false).map Grid.toRows)
private def box22827_12_gram21_left : Option (Grid 12) := box22827_12_gram21_leftRows.map Grid.ofRows
private theorem box22827_12_gram21_left_eq : splitChild? row22827Orientation.signs box22827_12_gram21_run0 0 0 6 10 (88791319707849) false = box22827_12_gram21_left := by decide +kernel

private def box22827_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_12_gram21_run0 0 0 6 10 (88791319707849) true).map Grid.toRows)
private def box22827_12_gram21_right : Option (Grid 12) := box22827_12_gram21_rightRows.map Grid.ofRows
private theorem box22827_12_gram21_right_eq : splitChild? row22827Orientation.signs box22827_12_gram21_run0 0 0 6 10 (88791319707849) true = box22827_12_gram21_right := by decide +kernel

private def box22827_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_12_gram21_left.bind (run row22827Orientation.signs 15 0x825353828532851085b7b7a487648264806484ba85b6b8a6b4a6427676a4))).map Grid.toRows)
private def box22827_12_gram22_run0 : Option (Grid 12) := box22827_12_gram22_run0Rows.map Grid.ofRows
private theorem box22827_12_gram22_run0_eq : (box22827_12_gram21_left.bind (run row22827Orientation.signs 15 0x825353828532851085b7b7a487648264806484ba85b6b8a6b4a6427676a4)) = box22827_12_gram22_run0 := by decide +kernel

private theorem box22827_12_gram22_run : box22827_12_gram21_left.bind (run row22827Orientation.signs 15 0x825353828532851085b7b7a487648264806484ba85b6b8a6b4a6427676a4) = box22827_12_gram22_run0 :=
  box22827_12_gram22_run0_eq

def box22827_12_gram22 : Tree 12 := .close 15 0x825353828532851085b7b7a487648264806484ba85b6b8a6b4a6427676a4
private theorem box22827_12_gram22_checked : box22827_12_gram22.checkToFrom row22827Orientation.signs (fun _ => false) box22827_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box22827_12_gram22_run (by decide +kernel)

private def box22827_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_12_gram21_right.bind (run row22827Orientation.signs 18 0x82538532851085b753b7b386b7a487648264806463a963a885b6b8a6b4a684a6427676a4))).map Grid.toRows)
private def box22827_12_gram23_run0 : Option (Grid 12) := box22827_12_gram23_run0Rows.map Grid.ofRows
private theorem box22827_12_gram23_run0_eq : (box22827_12_gram21_right.bind (run row22827Orientation.signs 18 0x82538532851085b753b7b386b7a487648264806463a963a885b6b8a6b4a684a6427676a4)) = box22827_12_gram23_run0 := by decide +kernel

private theorem box22827_12_gram23_run : box22827_12_gram21_right.bind (run row22827Orientation.signs 18 0x82538532851085b753b7b386b7a487648264806463a963a885b6b8a6b4a684a6427676a4) = box22827_12_gram23_run0 :=
  box22827_12_gram23_run0_eq

def box22827_12_gram23 : Tree 12 := .close 18 0x82538532851085b753b7b386b7a487648264806463a963a885b6b8a6b4a684a6427676a4
private theorem box22827_12_gram23_checked : box22827_12_gram23.checkToFrom row22827Orientation.signs (fun _ => false) box22827_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box22827_12_gram23_run (by decide +kernel)

def box22827_12_gram21 : Tree 12 := .split 3 0x803265b7b486 6 10 (88791319707849) box22827_12_gram22 box22827_12_gram23
private theorem box22827_12_gram21_checked : box22827_12_gram21.checkToFrom row22827Orientation.signs (fun _ => false) box22827_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box22827_12_gram21_run box22827_12_gram21_left_eq box22827_12_gram21_right_eq box22827_12_gram22_checked box22827_12_gram23_checked

def box22827_12_gram17 : Tree 12 := .split 5 0x92839832b8a698a692a6 4 6 (-45642426787194) box22827_12_gram18 box22827_12_gram21
private theorem box22827_12_gram17_checked : box22827_12_gram17.checkToFrom row22827Orientation.signs (fun _ => false) box22827_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box22827_12_gram17_run box22827_12_gram17_left_eq box22827_12_gram17_right_eq box22827_12_gram18_checked box22827_12_gram21_checked

def box22827_12_gram11 : Tree 12 := .split 1 0x6194 6 10 (80218040072258) box22827_12_gram12 box22827_12_gram17
private theorem box22827_12_gram11_checked : box22827_12_gram11.checkToFrom row22827Orientation.signs (fun _ => false) box22827_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box22827_12_gram11_run box22827_12_gram11_left_eq box22827_12_gram11_right_eq box22827_12_gram12_checked box22827_12_gram17_checked

def box22827_12_gram3 : Tree 12 := .split 1 0x63a8 4 6 (-62506491315678) box22827_12_gram4 box22827_12_gram11
private theorem box22827_12_gram3_checked : box22827_12_gram3.checkToFrom row22827Orientation.signs (fun _ => false) box22827_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box22827_12_gram3_run box22827_12_gram3_left_eq box22827_12_gram3_right_eq box22827_12_gram4_checked box22827_12_gram11_checked

def box22827_12_gram1 : Tree 12 := .split 15 0x502121303210215321303210215321303210215321303210215321303210 6 10 (63071480801075) box22827_12_gram2 box22827_12_gram3
private theorem box22827_12_gram1_checked : box22827_12_gram1.checkToFrom row22827Orientation.signs (fun _ => false) box22827_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box22827_12_gram1_run box22827_12_gram1_left_eq box22827_12_gram1_right_eq box22827_12_gram2_checked box22827_12_gram3_checked

private def box22827_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_12_gram0_right.bind (run row22827Orientation.signs 32 0xa0b6b062b253a690321073b5b375b2732153502121303210b38673b5b893215321303210b38698632153b8712130321063a9b0a963a876a4a0642153a062873221303210))).map Grid.toRows)
private def box22827_12_gram24_run0 : Option (Grid 12) := box22827_12_gram24_run0Rows.map Grid.ofRows
private theorem box22827_12_gram24_run0_eq : (box22827_12_gram0_right.bind (run row22827Orientation.signs 32 0xa0b6b062b253a690321073b5b375b2732153502121303210b38673b5b893215321303210b38698632153b8712130321063a9b0a963a876a4a0642153a062873221303210)) = box22827_12_gram24_run0 := by decide +kernel

private def box22827_12_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_12_gram24_run0.bind (run row22827Orientation.signs 2 0xa0b6b062))).map Grid.toRows)
private def box22827_12_gram24_run32 : Option (Grid 12) := box22827_12_gram24_run32Rows.map Grid.ofRows
private theorem box22827_12_gram24_run32_eq : (box22827_12_gram24_run0.bind (run row22827Orientation.signs 2 0xa0b6b062)) = box22827_12_gram24_run32 := by decide +kernel

private theorem box22827_12_gram24_run : box22827_12_gram0_right.bind (run row22827Orientation.signs 34 0xa0b6b062b253a690321073b5b375b2732153502121303210b38673b5b893215321303210b38698632153b8712130321063a9b0a963a876a4a0642153a062873221303210) = box22827_12_gram24_run32 :=
  run_from_eq row22827Orientation.signs 32 2 0xa0b6b062b253a690321073b5b375b2732153502121303210b38673b5b893215321303210b38698632153b8712130321063a9b0a963a876a4a0642153a062873221303210 box22827_12_gram24_run0_eq (box22827_12_gram24_run32_eq)

private def box22827_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_12_gram24_run32 0 0 4 6 (-62506491315678) false).map Grid.toRows)
private def box22827_12_gram24_left : Option (Grid 12) := box22827_12_gram24_leftRows.map Grid.ofRows
private theorem box22827_12_gram24_left_eq : splitChild? row22827Orientation.signs box22827_12_gram24_run32 0 0 4 6 (-62506491315678) false = box22827_12_gram24_left := by decide +kernel

private def box22827_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_12_gram24_run32 0 0 4 6 (-62506491315678) true).map Grid.toRows)
private def box22827_12_gram24_right : Option (Grid 12) := box22827_12_gram24_rightRows.map Grid.ofRows
private theorem box22827_12_gram24_right_eq : splitChild? row22827Orientation.signs box22827_12_gram24_run32 0 0 4 6 (-62506491315678) true = box22827_12_gram24_right := by decide +kernel

private def box22827_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_12_gram24_left.bind (run row22827Orientation.signs 9 0xb26060bab0a9a0b6a9749764a06497b3a640))).map Grid.toRows)
private def box22827_12_gram25_run0 : Option (Grid 12) := box22827_12_gram25_run0Rows.map Grid.ofRows
private theorem box22827_12_gram25_run0_eq : (box22827_12_gram24_left.bind (run row22827Orientation.signs 9 0xb26060bab0a9a0b6a9749764a06497b3a640)) = box22827_12_gram25_run0 := by decide +kernel

private theorem box22827_12_gram25_run : box22827_12_gram24_left.bind (run row22827Orientation.signs 9 0xb26060bab0a9a0b6a9749764a06497b3a640) = box22827_12_gram25_run0 :=
  box22827_12_gram25_run0_eq

def box22827_12_gram25 : Tree 12 := .close 9 0xb26060bab0a9a0b6a9749764a06497b3a640
private theorem box22827_12_gram25_checked : box22827_12_gram25.checkToFrom row22827Orientation.signs (fun _ => false) box22827_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box22827_12_gram25_run (by decide +kernel)

private def box22827_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_12_gram24_right.bind (run row22827Orientation.signs 6 0x805285b665b28032b0a9a064))).map Grid.toRows)
private def box22827_12_gram26_run0 : Option (Grid 12) := box22827_12_gram26_run0Rows.map Grid.ofRows
private theorem box22827_12_gram26_run0_eq : (box22827_12_gram24_right.bind (run row22827Orientation.signs 6 0x805285b665b28032b0a9a064)) = box22827_12_gram26_run0 := by decide +kernel

private theorem box22827_12_gram26_run : box22827_12_gram24_right.bind (run row22827Orientation.signs 6 0x805285b665b28032b0a9a064) = box22827_12_gram26_run0 :=
  box22827_12_gram26_run0_eq

private def box22827_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_12_gram26_run0 0 0 6 10 (125890545030968) false).map Grid.toRows)
private def box22827_12_gram26_left : Option (Grid 12) := box22827_12_gram26_leftRows.map Grid.ofRows
private theorem box22827_12_gram26_left_eq : splitChild? row22827Orientation.signs box22827_12_gram26_run0 0 0 6 10 (125890545030968) false = box22827_12_gram26_left := by decide +kernel

private def box22827_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_12_gram26_run0 0 0 6 10 (125890545030968) true).map Grid.toRows)
private def box22827_12_gram26_right : Option (Grid 12) := box22827_12_gram26_rightRows.map Grid.ofRows
private theorem box22827_12_gram26_right_eq : splitChild? row22827Orientation.signs box22827_12_gram26_run0 0 0 6 10 (125890545030968) true = box22827_12_gram26_right := by decide +kernel

private def box22827_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_12_gram26_left.bind (run row22827Orientation.signs 12 0x8253538285328510321085b680b650b6b8a6b0a621858510))).map Grid.toRows)
private def box22827_12_gram27_run0 : Option (Grid 12) := box22827_12_gram27_run0Rows.map Grid.ofRows
private theorem box22827_12_gram27_run0_eq : (box22827_12_gram26_left.bind (run row22827Orientation.signs 12 0x8253538285328510321085b680b650b6b8a6b0a621858510)) = box22827_12_gram27_run0 := by decide +kernel

private theorem box22827_12_gram27_run : box22827_12_gram26_left.bind (run row22827Orientation.signs 12 0x8253538285328510321085b680b650b6b8a6b0a621858510) = box22827_12_gram27_run0 :=
  box22827_12_gram27_run0_eq

def box22827_12_gram27 : Tree 12 := .close 12 0x8253538285328510321085b680b650b6b8a6b0a621858510
private theorem box22827_12_gram27_checked : box22827_12_gram27.checkToFrom row22827Orientation.signs (fun _ => false) box22827_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box22827_12_gram27_run (by decide +kernel)

private def box22827_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_12_gram26_right.bind (run row22827Orientation.signs 9 0x53a885b7a5b6a3b6b8a6a396a67487328510))).map Grid.toRows)
private def box22827_12_gram28_run0 : Option (Grid 12) := box22827_12_gram28_run0Rows.map Grid.ofRows
private theorem box22827_12_gram28_run0_eq : (box22827_12_gram26_right.bind (run row22827Orientation.signs 9 0x53a885b7a5b6a3b6b8a6a396a67487328510)) = box22827_12_gram28_run0 := by decide +kernel

private theorem box22827_12_gram28_run : box22827_12_gram26_right.bind (run row22827Orientation.signs 9 0x53a885b7a5b6a3b6b8a6a396a67487328510) = box22827_12_gram28_run0 :=
  box22827_12_gram28_run0_eq

def box22827_12_gram28 : Tree 12 := .close 9 0x53a885b7a5b6a3b6b8a6a396a67487328510
private theorem box22827_12_gram28_checked : box22827_12_gram28.checkToFrom row22827Orientation.signs (fun _ => false) box22827_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box22827_12_gram28_run (by decide +kernel)

def box22827_12_gram26 : Tree 12 := .split 6 0x805285b665b28032b0a9a064 6 10 (125890545030968) box22827_12_gram27 box22827_12_gram28
private theorem box22827_12_gram26_checked : box22827_12_gram26.checkToFrom row22827Orientation.signs (fun _ => false) box22827_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box22827_12_gram26_run box22827_12_gram26_left_eq box22827_12_gram26_right_eq box22827_12_gram27_checked box22827_12_gram28_checked

def box22827_12_gram24 : Tree 12 := .split 34 0xa0b6b062b253a690321073b5b375b2732153502121303210b38673b5b893215321303210b38698632153b8712130321063a9b0a963a876a4a0642153a062873221303210 4 6 (-62506491315678) box22827_12_gram25 box22827_12_gram26
private theorem box22827_12_gram24_checked : box22827_12_gram24.checkToFrom row22827Orientation.signs (fun _ => false) box22827_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box22827_12_gram24_run box22827_12_gram24_left_eq box22827_12_gram24_right_eq box22827_12_gram25_checked box22827_12_gram26_checked

def box22827_12_gram0 : Tree 12 := .split 17 0xb3752153543164902130321064b9b3a9b096b17521842153a3827382438273513280 6 10 (97364599343441) box22827_12_gram1 box22827_12_gram24
private theorem box22827_12_gram0_checked : box22827_12_gram0.checkToFrom row22827Orientation.signs (fun _ => false) box22827_12_start = true :=
  Tree.checkToFrom_split_eq box22827_12_gram0_run box22827_12_gram0_left_eq box22827_12_gram0_right_eq box22827_12_gram1_checked box22827_12_gram24_checked

def box22827_12 : CoherenceTree 12 := .box box22827_12_gram0

theorem box22827_12_checked : box22827_12.withAngles row22827Pattern row22827Orientation.signs row22827Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22827Pattern) (s := row22827Orientation.signs) (cuts := row22827Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box22827_12_gram0)
    box22827_12_start_eq box22827_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
