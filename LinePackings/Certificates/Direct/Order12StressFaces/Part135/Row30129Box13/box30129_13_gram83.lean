module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box13.Bounds

/-! # Gram checks for row 30129 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram82_left.bind (run row30129Orientation.signs 5 0xb2a5a28585ba86b5ba85))).map Grid.toRows)
private def box30129_13_gram83_run0 : Option (Grid 12) := box30129_13_gram83_run0Rows.map Grid.ofRows
private theorem box30129_13_gram83_run0_eq : (box30129_13_gram82_left.bind (run row30129Orientation.signs 5 0xb2a5a28585ba86b5ba85)) = box30129_13_gram83_run0 := by decide +kernel

private theorem box30129_13_gram83_run : box30129_13_gram82_left.bind (run row30129Orientation.signs 5 0xb2a5a28585ba86b5ba85) = box30129_13_gram83_run0 :=
  box30129_13_gram83_run0_eq

private def box30129_13_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram83_run0 0 0 4 5 (74447340409643) false).map Grid.toRows)
private def box30129_13_gram83_left : Option (Grid 12) := box30129_13_gram83_leftRows.map Grid.ofRows
private theorem box30129_13_gram83_left_eq : splitChild? row30129Orientation.signs box30129_13_gram83_run0 0 0 4 5 (74447340409643) false = box30129_13_gram83_left := by decide +kernel

private def box30129_13_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram83_run0 0 0 4 5 (74447340409643) true).map Grid.toRows)
private def box30129_13_gram83_right : Option (Grid 12) := box30129_13_gram83_rightRows.map Grid.ofRows
private theorem box30129_13_gram83_right_eq : splitChild? row30129Orientation.signs box30129_13_gram83_run0 0 0 4 5 (74447340409643) true = box30129_13_gram83_right := by decide +kernel

private def box30129_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram83_left.bind (run row30129Orientation.signs 9 0xb48554919154549142b872a5b49542959154))).map Grid.toRows)
private def box30129_13_gram84_run0 : Option (Grid 12) := box30129_13_gram84_run0Rows.map Grid.ofRows
private theorem box30129_13_gram84_run0_eq : (box30129_13_gram83_left.bind (run row30129Orientation.signs 9 0xb48554919154549142b872a5b49542959154)) = box30129_13_gram84_run0 := by decide +kernel

private theorem box30129_13_gram84_run : box30129_13_gram83_left.bind (run row30129Orientation.signs 9 0xb48554919154549142b872a5b49542959154) = box30129_13_gram84_run0 :=
  box30129_13_gram84_run0_eq

private def box30129_13_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram84_run0 0 0 2 8 (-105525440703542) false).map Grid.toRows)
private def box30129_13_gram84_left : Option (Grid 12) := box30129_13_gram84_leftRows.map Grid.ofRows
private theorem box30129_13_gram84_left_eq : splitChild? row30129Orientation.signs box30129_13_gram84_run0 0 0 2 8 (-105525440703542) false = box30129_13_gram84_left := by decide +kernel

private def box30129_13_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram84_run0 0 0 2 8 (-105525440703542) true).map Grid.toRows)
private def box30129_13_gram84_right : Option (Grid 12) := box30129_13_gram84_rightRows.map Grid.ofRows
private theorem box30129_13_gram84_right_eq : splitChild? row30129Orientation.signs box30129_13_gram84_run0 0 0 2 8 (-105525440703542) true = box30129_13_gram84_right := by decide +kernel

private def box30129_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram84_left.bind (run row30129Orientation.signs 11 0x54916120b25491542154549142b87594b19421949154))).map Grid.toRows)
private def box30129_13_gram85_run0 : Option (Grid 12) := box30129_13_gram85_run0Rows.map Grid.ofRows
private theorem box30129_13_gram85_run0_eq : (box30129_13_gram84_left.bind (run row30129Orientation.signs 11 0x54916120b25491542154549142b87594b19421949154)) = box30129_13_gram85_run0 := by decide +kernel

private theorem box30129_13_gram85_run : box30129_13_gram84_left.bind (run row30129Orientation.signs 11 0x54916120b25491542154549142b87594b19421949154) = box30129_13_gram85_run0 :=
  box30129_13_gram85_run0_eq

private def box30129_13_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram85_run0 0 0 5 8 (-112154747085334) false).map Grid.toRows)
private def box30129_13_gram85_left : Option (Grid 12) := box30129_13_gram85_leftRows.map Grid.ofRows
private theorem box30129_13_gram85_left_eq : splitChild? row30129Orientation.signs box30129_13_gram85_run0 0 0 5 8 (-112154747085334) false = box30129_13_gram85_left := by decide +kernel

private def box30129_13_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram85_run0 0 0 5 8 (-112154747085334) true).map Grid.toRows)
private def box30129_13_gram85_right : Option (Grid 12) := box30129_13_gram85_rightRows.map Grid.ofRows
private theorem box30129_13_gram85_right_eq : splitChild? row30129Orientation.signs box30129_13_gram85_run0 0 0 5 8 (-112154747085334) true = box30129_13_gram85_right := by decide +kernel

private def box30129_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram85_left.bind (run row30129Orientation.signs 32 0x60737642604260a1a071407164517041a1b561b572a57195ba8575947063a062406261526052a642764265426451502185ba74b971b942b8a6b5a4b564b5a2b582b561b5b7a5b2a5ba85a285b194b284b754725421546152654285ba64b842b861b8b5a886b581b5b2a5ba85b485a285b185))).map Grid.toRows)
private def box30129_13_gram86_run0 : Option (Grid 12) := box30129_13_gram86_run0Rows.map Grid.ofRows
private theorem box30129_13_gram86_run0_eq : (box30129_13_gram85_left.bind (run row30129Orientation.signs 32 0x60737642604260a1a071407164517041a1b561b572a57195ba8575947063a062406261526052a642764265426451502185ba74b971b942b8a6b5a4b564b5a2b582b561b5b7a5b2a5ba85a285b194b284b754725421546152654285ba64b842b861b8b5a886b581b5b2a5ba85b485a285b185)) = box30129_13_gram86_run0 := by decide +kernel

private def box30129_13_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram86_run0.bind (run row30129Orientation.signs 25 0x60737642604260a1a071407164517041a1b561b572a57195ba8575947063a062406261526052a642764265426451502185ba))).map Grid.toRows)
private def box30129_13_gram86_run32 : Option (Grid 12) := box30129_13_gram86_run32Rows.map Grid.ofRows
private theorem box30129_13_gram86_run32_eq : (box30129_13_gram86_run0.bind (run row30129Orientation.signs 25 0x60737642604260a1a071407164517041a1b561b572a57195ba8575947063a062406261526052a642764265426451502185ba)) = box30129_13_gram86_run32 := by decide +kernel

private theorem box30129_13_gram86_run : box30129_13_gram85_left.bind (run row30129Orientation.signs 57 0x60737642604260a1a071407164517041a1b561b572a57195ba8575947063a062406261526052a642764265426451502185ba74b971b942b8a6b5a4b564b5a2b582b561b5b7a5b2a5ba85a285b194b284b754725421546152654285ba64b842b861b8b5a886b581b5b2a5ba85b485a285b185) = box30129_13_gram86_run32 :=
  run_from_eq row30129Orientation.signs 32 25 0x60737642604260a1a071407164517041a1b561b572a57195ba8575947063a062406261526052a642764265426451502185ba74b971b942b8a6b5a4b564b5a2b582b561b5b7a5b2a5ba85a285b194b284b754725421546152654285ba64b842b861b8b5a886b581b5b2a5ba85b485a285b185 box30129_13_gram86_run0_eq (box30129_13_gram86_run32_eq)

def box30129_13_gram86 : Tree 12 := .close 57 0x60737642604260a1a071407164517041a1b561b572a57195ba8575947063a062406261526052a642764265426451502185ba74b971b942b8a6b5a4b564b5a2b582b561b5b7a5b2a5ba85a285b194b284b754725421546152654285ba64b842b861b8b5a886b581b5b2a5ba85b485a285b185
private theorem box30129_13_gram86_checked : box30129_13_gram86.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram85_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram86_run (by decide +kernel)

private def box30129_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram85_right.bind (run row30129Orientation.signs 5 0x52848254854242858254))).map Grid.toRows)
private def box30129_13_gram87_run0 : Option (Grid 12) := box30129_13_gram87_run0Rows.map Grid.ofRows
private theorem box30129_13_gram87_run0_eq : (box30129_13_gram85_right.bind (run row30129Orientation.signs 5 0x52848254854242858254)) = box30129_13_gram87_run0 := by decide +kernel

private theorem box30129_13_gram87_run : box30129_13_gram85_right.bind (run row30129Orientation.signs 5 0x52848254854242858254) = box30129_13_gram87_run0 :=
  box30129_13_gram87_run0_eq

def box30129_13_gram87 : Tree 12 := .close 5 0x52848254854242858254
private theorem box30129_13_gram87_checked : box30129_13_gram87.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram85_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram87_run (by decide +kernel)

def box30129_13_gram85 : Tree 12 := .split 11 0x54916120b25491542154549142b87594b19421949154 5 8 (-112154747085334) box30129_13_gram86 box30129_13_gram87
private theorem box30129_13_gram85_checked : box30129_13_gram85.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram84_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram85_run box30129_13_gram85_left_eq box30129_13_gram85_right_eq box30129_13_gram86_checked box30129_13_gram87_checked

private def box30129_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram84_right.bind (run row30129Orientation.signs 9 0xa482a45242b8a2b582b5b2a5a285b284b254))).map Grid.toRows)
private def box30129_13_gram88_run0 : Option (Grid 12) := box30129_13_gram88_run0Rows.map Grid.ofRows
private theorem box30129_13_gram88_run0_eq : (box30129_13_gram84_right.bind (run row30129Orientation.signs 9 0xa482a45242b8a2b582b5b2a5a285b284b254)) = box30129_13_gram88_run0 := by decide +kernel

private theorem box30129_13_gram88_run : box30129_13_gram84_right.bind (run row30129Orientation.signs 9 0xa482a45242b8a2b582b5b2a5a285b284b254) = box30129_13_gram88_run0 :=
  box30129_13_gram88_run0_eq

def box30129_13_gram88 : Tree 12 := .close 9 0xa482a45242b8a2b582b5b2a5a285b284b254
private theorem box30129_13_gram88_checked : box30129_13_gram88.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram84_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram88_run (by decide +kernel)

def box30129_13_gram84 : Tree 12 := .split 9 0xb48554919154549142b872a5b49542959154 2 8 (-105525440703542) box30129_13_gram85 box30129_13_gram88
private theorem box30129_13_gram84_checked : box30129_13_gram84.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram83_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram84_run box30129_13_gram84_left_eq box30129_13_gram84_right_eq box30129_13_gram85_checked box30129_13_gram88_checked

private def box30129_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram83_right.bind (run row30129Orientation.signs 5 0x4251219442b8b4859154))).map Grid.toRows)
private def box30129_13_gram89_run0 : Option (Grid 12) := box30129_13_gram89_run0Rows.map Grid.ofRows
private theorem box30129_13_gram89_run0_eq : (box30129_13_gram83_right.bind (run row30129Orientation.signs 5 0x4251219442b8b4859154)) = box30129_13_gram89_run0 := by decide +kernel

private theorem box30129_13_gram89_run : box30129_13_gram83_right.bind (run row30129Orientation.signs 5 0x4251219442b8b4859154) = box30129_13_gram89_run0 :=
  box30129_13_gram89_run0_eq

private def box30129_13_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram89_run0 0 0 2 8 (-105525440703542) false).map Grid.toRows)
private def box30129_13_gram89_left : Option (Grid 12) := box30129_13_gram89_leftRows.map Grid.ofRows
private theorem box30129_13_gram89_left_eq : splitChild? row30129Orientation.signs box30129_13_gram89_run0 0 0 2 8 (-105525440703542) false = box30129_13_gram89_left := by decide +kernel

private def box30129_13_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram89_run0 0 0 2 8 (-105525440703542) true).map Grid.toRows)
private def box30129_13_gram89_right : Option (Grid 12) := box30129_13_gram89_rightRows.map Grid.ofRows
private theorem box30129_13_gram89_right_eq : splitChild? row30129Orientation.signs box30129_13_gram89_run0 0 0 2 8 (-105525440703542) true = box30129_13_gram89_right := by decide +kernel

private def box30129_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram89_left.bind (run row30129Orientation.signs 4 0xb2944251219442b8))).map Grid.toRows)
private def box30129_13_gram90_run0 : Option (Grid 12) := box30129_13_gram90_run0Rows.map Grid.ofRows
private theorem box30129_13_gram90_run0_eq : (box30129_13_gram89_left.bind (run row30129Orientation.signs 4 0xb2944251219442b8)) = box30129_13_gram90_run0 := by decide +kernel

private theorem box30129_13_gram90_run : box30129_13_gram89_left.bind (run row30129Orientation.signs 4 0xb2944251219442b8) = box30129_13_gram90_run0 :=
  box30129_13_gram90_run0_eq

private def box30129_13_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram90_run0 0 0 5 8 (-112154747085334) false).map Grid.toRows)
private def box30129_13_gram90_left : Option (Grid 12) := box30129_13_gram90_leftRows.map Grid.ofRows
private theorem box30129_13_gram90_left_eq : splitChild? row30129Orientation.signs box30129_13_gram90_run0 0 0 5 8 (-112154747085334) false = box30129_13_gram90_left := by decide +kernel

private def box30129_13_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram90_run0 0 0 5 8 (-112154747085334) true).map Grid.toRows)
private def box30129_13_gram90_right : Option (Grid 12) := box30129_13_gram90_rightRows.map Grid.ofRows
private theorem box30129_13_gram90_right_eq : splitChild? row30129Orientation.signs box30129_13_gram90_run0 0 0 5 8 (-112154747085334) true = box30129_13_gram90_right := by decide +kernel

private def box30129_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram90_left.bind (run row30129Orientation.signs 32 0xa092a97290729052904250b1a0717120721092a572a5a985a2857063b062406260527642654250b16451b25142517230321085ba54b842b864b5a2b521b5b2a572a57195ba85a28591547063b062615260527642654250b16451b25142513120321085ba54b842b864b5a2b521b5b2a572a5ba85a285728565b2b0626152605265426451b251425150213120321085ba54b842b861b8759864b5a2b581b521b5b2a5ba85a28598b4b294b19461526542425185ba64b854b842b8b5a886b5b2a5ba85b485a285b185))).map Grid.toRows)
private def box30129_13_gram91_run0 : Option (Grid 12) := box30129_13_gram91_run0Rows.map Grid.ofRows
private theorem box30129_13_gram91_run0_eq : (box30129_13_gram90_left.bind (run row30129Orientation.signs 32 0xa092a97290729052904250b1a0717120721092a572a5a985a2857063b062406260527642654250b16451b25142517230321085ba54b842b864b5a2b521b5b2a572a57195ba85a28591547063b062615260527642654250b16451b25142513120321085ba54b842b864b5a2b521b5b2a572a5ba85a285728565b2b0626152605265426451b251425150213120321085ba54b842b861b8759864b5a2b581b521b5b2a5ba85a28598b4b294b19461526542425185ba64b854b842b8b5a886b5b2a5ba85b485a285b185)) = box30129_13_gram91_run0 := by decide +kernel

private def box30129_13_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram91_run0.bind (run row30129Orientation.signs 32 0xa092a97290729052904250b1a0717120721092a572a5a985a2857063b062406260527642654250b16451b25142517230321085ba54b842b864b5a2b521b5b2a572a57195ba85a28591547063b062615260527642654250b16451b25142513120321085ba54b842b864b5a2b521b5b2a572a5ba85a285728565b2b0626152605265426451b2514251))).map Grid.toRows)
private def box30129_13_gram91_run32 : Option (Grid 12) := box30129_13_gram91_run32Rows.map Grid.ofRows
private theorem box30129_13_gram91_run32_eq : (box30129_13_gram91_run0.bind (run row30129Orientation.signs 32 0xa092a97290729052904250b1a0717120721092a572a5a985a2857063b062406260527642654250b16451b25142517230321085ba54b842b864b5a2b521b5b2a572a57195ba85a28591547063b062615260527642654250b16451b25142513120321085ba54b842b864b5a2b521b5b2a572a5ba85a285728565b2b0626152605265426451b2514251)) = box30129_13_gram91_run32 := by decide +kernel

private def box30129_13_gram91_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram91_run32.bind (run row30129Orientation.signs 32 0xa092a97290729052904250b1a0717120721092a572a5a985a2857063b062406260527642654250b16451b25142517230321085ba54b842b864b5a2b521b5b2a572a57195ba85a285))).map Grid.toRows)
private def box30129_13_gram91_run64 : Option (Grid 12) := box30129_13_gram91_run64Rows.map Grid.ofRows
private theorem box30129_13_gram91_run64_eq : (box30129_13_gram91_run32.bind (run row30129Orientation.signs 32 0xa092a97290729052904250b1a0717120721092a572a5a985a2857063b062406260527642654250b16451b25142517230321085ba54b842b864b5a2b521b5b2a572a57195ba85a285)) = box30129_13_gram91_run64 := by decide +kernel

private def box30129_13_gram91_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram91_run64.bind (run row30129Orientation.signs 4 0xa092a97290729052))).map Grid.toRows)
private def box30129_13_gram91_run96 : Option (Grid 12) := box30129_13_gram91_run96Rows.map Grid.ofRows
private theorem box30129_13_gram91_run96_eq : (box30129_13_gram91_run64.bind (run row30129Orientation.signs 4 0xa092a97290729052)) = box30129_13_gram91_run96 := by decide +kernel

private theorem box30129_13_gram91_run : box30129_13_gram90_left.bind (run row30129Orientation.signs 100 0xa092a97290729052904250b1a0717120721092a572a5a985a2857063b062406260527642654250b16451b25142517230321085ba54b842b864b5a2b521b5b2a572a57195ba85a28591547063b062615260527642654250b16451b25142513120321085ba54b842b864b5a2b521b5b2a572a5ba85a285728565b2b0626152605265426451b251425150213120321085ba54b842b861b8759864b5a2b581b521b5b2a5ba85a28598b4b294b19461526542425185ba64b854b842b8b5a886b5b2a5ba85b485a285b185) = box30129_13_gram91_run96 :=
  run_from_eq row30129Orientation.signs 32 68 0xa092a97290729052904250b1a0717120721092a572a5a985a2857063b062406260527642654250b16451b25142517230321085ba54b842b864b5a2b521b5b2a572a57195ba85a28591547063b062615260527642654250b16451b25142513120321085ba54b842b864b5a2b521b5b2a572a5ba85a285728565b2b0626152605265426451b251425150213120321085ba54b842b861b8759864b5a2b581b521b5b2a5ba85a28598b4b294b19461526542425185ba64b854b842b8b5a886b5b2a5ba85b485a285b185 box30129_13_gram91_run0_eq (run_from_eq row30129Orientation.signs 32 36 0xa092a97290729052904250b1a0717120721092a572a5a985a2857063b062406260527642654250b16451b25142517230321085ba54b842b864b5a2b521b5b2a572a57195ba85a28591547063b062615260527642654250b16451b25142513120321085ba54b842b864b5a2b521b5b2a572a5ba85a285728565b2b0626152605265426451b2514251 box30129_13_gram91_run32_eq (run_from_eq row30129Orientation.signs 32 4 0xa092a97290729052904250b1a0717120721092a572a5a985a2857063b062406260527642654250b16451b25142517230321085ba54b842b864b5a2b521b5b2a572a57195ba85a285 box30129_13_gram91_run64_eq (box30129_13_gram91_run96_eq)))

def box30129_13_gram91 : Tree 12 := .close 100 0xa092a97290729052904250b1a0717120721092a572a5a985a2857063b062406260527642654250b16451b25142517230321085ba54b842b864b5a2b521b5b2a572a57195ba85a28591547063b062615260527642654250b16451b25142513120321085ba54b842b864b5a2b521b5b2a572a5ba85a285728565b2b0626152605265426451b251425150213120321085ba54b842b861b8759864b5a2b581b521b5b2a5ba85a28598b4b294b19461526542425185ba64b854b842b8b5a886b5b2a5ba85b485a285b185
private theorem box30129_13_gram91_checked : box30129_13_gram91.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram90_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram91_run (by decide +kernel)

private def box30129_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram90_right.bind (run row30129Orientation.signs 4 0x42b8b2a5a285b185))).map Grid.toRows)
private def box30129_13_gram92_run0 : Option (Grid 12) := box30129_13_gram92_run0Rows.map Grid.ofRows
private theorem box30129_13_gram92_run0_eq : (box30129_13_gram90_right.bind (run row30129Orientation.signs 4 0x42b8b2a5a285b185)) = box30129_13_gram92_run0 := by decide +kernel

private theorem box30129_13_gram92_run : box30129_13_gram90_right.bind (run row30129Orientation.signs 4 0x42b8b2a5a285b185) = box30129_13_gram92_run0 :=
  box30129_13_gram92_run0_eq

private def box30129_13_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram92_run0 0 0 4 5 (95829129543431) false).map Grid.toRows)
private def box30129_13_gram92_left : Option (Grid 12) := box30129_13_gram92_leftRows.map Grid.ofRows
private theorem box30129_13_gram92_left_eq : splitChild? row30129Orientation.signs box30129_13_gram92_run0 0 0 4 5 (95829129543431) false = box30129_13_gram92_left := by decide +kernel

private def box30129_13_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram92_run0 0 0 4 5 (95829129543431) true).map Grid.toRows)
private def box30129_13_gram92_right : Option (Grid 12) := box30129_13_gram92_rightRows.map Grid.ofRows
private theorem box30129_13_gram92_right_eq : splitChild? row30129Orientation.signs box30129_13_gram92_run0 0 0 4 5 (95829129543431) true = box30129_13_gram92_right := by decide +kernel

private def box30129_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram92_left.bind (run row30129Orientation.signs 3 0x759491544251))).map Grid.toRows)
private def box30129_13_gram93_run0 : Option (Grid 12) := box30129_13_gram93_run0Rows.map Grid.ofRows
private theorem box30129_13_gram93_run0_eq : (box30129_13_gram92_left.bind (run row30129Orientation.signs 3 0x759491544251)) = box30129_13_gram93_run0 := by decide +kernel

private theorem box30129_13_gram93_run : box30129_13_gram92_left.bind (run row30129Orientation.signs 3 0x759491544251) = box30129_13_gram93_run0 :=
  box30129_13_gram93_run0_eq

private def box30129_13_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram93_run0 0 0 2 8 (-122764531558881) false).map Grid.toRows)
private def box30129_13_gram93_left : Option (Grid 12) := box30129_13_gram93_leftRows.map Grid.ofRows
private theorem box30129_13_gram93_left_eq : splitChild? row30129Orientation.signs box30129_13_gram93_run0 0 0 2 8 (-122764531558881) false = box30129_13_gram93_left := by decide +kernel

private def box30129_13_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram93_run0 0 0 2 8 (-122764531558881) true).map Grid.toRows)
private def box30129_13_gram93_right : Option (Grid 12) := box30129_13_gram93_rightRows.map Grid.ofRows
private theorem box30129_13_gram93_right_eq : splitChild? row30129Orientation.signs box30129_13_gram93_run0 0 0 2 8 (-122764531558881) true = box30129_13_gram93_right := by decide +kernel

private def box30129_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram93_left.bind (run row30129Orientation.signs 8 0x3210615231203210b294215442b86582))).map Grid.toRows)
private def box30129_13_gram94_run0 : Option (Grid 12) := box30129_13_gram94_run0Rows.map Grid.ofRows
private theorem box30129_13_gram94_run0_eq : (box30129_13_gram93_left.bind (run row30129Orientation.signs 8 0x3210615231203210b294215442b86582)) = box30129_13_gram94_run0 := by decide +kernel

private theorem box30129_13_gram94_run : box30129_13_gram93_left.bind (run row30129Orientation.signs 8 0x3210615231203210b294215442b86582) = box30129_13_gram94_run0 :=
  box30129_13_gram94_run0_eq

private def box30129_13_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram94_run0 0 0 5 8 (-99360185795851) false).map Grid.toRows)
private def box30129_13_gram94_left : Option (Grid 12) := box30129_13_gram94_leftRows.map Grid.ofRows
private theorem box30129_13_gram94_left_eq : splitChild? row30129Orientation.signs box30129_13_gram94_run0 0 0 5 8 (-99360185795851) false = box30129_13_gram94_left := by decide +kernel

private def box30129_13_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram94_run0 0 0 5 8 (-99360185795851) true).map Grid.toRows)
private def box30129_13_gram94_right : Option (Grid 12) := box30129_13_gram94_rightRows.map Grid.ofRows
private theorem box30129_13_gram94_right_eq : splitChild? row30129Orientation.signs box30129_13_gram94_run0 0 0 5 8 (-99360185795851) true = box30129_13_gram94_right := by decide +kernel

private def box30129_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram94_left.bind (run row30129Orientation.signs 32 0x607376426042407164517041712061207210719570634062605240527642754250b142b864b5b26572646582b06260527642654250b16451723064b5706386b26582b0626052764265426451502161baa6b586b564b5ba85b194b284215464b842b8b5a8b2a572a5b485a2857285b185))).map Grid.toRows)
private def box30129_13_gram95_run0 : Option (Grid 12) := box30129_13_gram95_run0Rows.map Grid.ofRows
private theorem box30129_13_gram95_run0_eq : (box30129_13_gram94_left.bind (run row30129Orientation.signs 32 0x607376426042407164517041712061207210719570634062605240527642754250b142b864b5b26572646582b06260527642654250b16451723064b5706386b26582b0626052764265426451502161baa6b586b564b5ba85b194b284215464b842b8b5a8b2a572a5b485a2857285b185)) = box30129_13_gram95_run0 := by decide +kernel

private def box30129_13_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram95_run0.bind (run row30129Orientation.signs 24 0x607376426042407164517041712061207210719570634062605240527642754250b142b864b5b26572646582b0626052))).map Grid.toRows)
private def box30129_13_gram95_run32 : Option (Grid 12) := box30129_13_gram95_run32Rows.map Grid.ofRows
private theorem box30129_13_gram95_run32_eq : (box30129_13_gram95_run0.bind (run row30129Orientation.signs 24 0x607376426042407164517041712061207210719570634062605240527642754250b142b864b5b26572646582b0626052)) = box30129_13_gram95_run32 := by decide +kernel

private theorem box30129_13_gram95_run : box30129_13_gram94_left.bind (run row30129Orientation.signs 56 0x607376426042407164517041712061207210719570634062605240527642754250b142b864b5b26572646582b06260527642654250b16451723064b5706386b26582b0626052764265426451502161baa6b586b564b5ba85b194b284215464b842b8b5a8b2a572a5b485a2857285b185) = box30129_13_gram95_run32 :=
  run_from_eq row30129Orientation.signs 32 24 0x607376426042407164517041712061207210719570634062605240527642754250b142b864b5b26572646582b06260527642654250b16451723064b5706386b26582b0626052764265426451502161baa6b586b564b5ba85b194b284215464b842b8b5a8b2a572a5b485a2857285b185 box30129_13_gram95_run0_eq (box30129_13_gram95_run32_eq)

def box30129_13_gram95 : Tree 12 := .close 56 0x607376426042407164517041712061207210719570634062605240527642754250b142b864b5b26572646582b06260527642654250b16451723064b5706386b26582b0626052764265426451502161baa6b586b564b5ba85b194b284215464b842b8b5a8b2a572a5b485a2857285b185
private theorem box30129_13_gram95_checked : box30129_13_gram95.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram94_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram95_run (by decide +kernel)

private def box30129_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram94_right.bind (run row30129Orientation.signs 32 0x607376426042407174516451704171206120721064b572a5719570636582406260524052764275426451504142b886b564b5b2657264765465824062615260526451502142b886b564b561b5b26521546582615261ba42b886b5b2656582a65264b886b572a5ba85a285b185b18465828152))).map Grid.toRows)
private def box30129_13_gram96_run0 : Option (Grid 12) := box30129_13_gram96_run0Rows.map Grid.ofRows
private theorem box30129_13_gram96_run0_eq : (box30129_13_gram94_right.bind (run row30129Orientation.signs 32 0x607376426042407174516451704171206120721064b572a5719570636582406260524052764275426451504142b886b564b5b2657264765465824062615260526451502142b886b564b561b5b26521546582615261ba42b886b5b2656582a65264b886b572a5ba85a285b185b18465828152)) = box30129_13_gram96_run0 := by decide +kernel

private def box30129_13_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram96_run0.bind (run row30129Orientation.signs 25 0x607376426042407174516451704171206120721064b572a5719570636582406260524052764275426451504142b886b564b5))).map Grid.toRows)
private def box30129_13_gram96_run32 : Option (Grid 12) := box30129_13_gram96_run32Rows.map Grid.ofRows
private theorem box30129_13_gram96_run32_eq : (box30129_13_gram96_run0.bind (run row30129Orientation.signs 25 0x607376426042407174516451704171206120721064b572a5719570636582406260524052764275426451504142b886b564b5)) = box30129_13_gram96_run32 := by decide +kernel

private theorem box30129_13_gram96_run : box30129_13_gram94_right.bind (run row30129Orientation.signs 57 0x607376426042407174516451704171206120721064b572a5719570636582406260524052764275426451504142b886b564b5b2657264765465824062615260526451502142b886b564b561b5b26521546582615261ba42b886b5b2656582a65264b886b572a5ba85a285b185b18465828152) = box30129_13_gram96_run32 :=
  run_from_eq row30129Orientation.signs 32 25 0x607376426042407174516451704171206120721064b572a5719570636582406260524052764275426451504142b886b564b5b2657264765465824062615260526451502142b886b564b561b5b26521546582615261ba42b886b5b2656582a65264b886b572a5ba85a285b185b18465828152 box30129_13_gram96_run0_eq (box30129_13_gram96_run32_eq)

def box30129_13_gram96 : Tree 12 := .close 57 0x607376426042407174516451704171206120721064b572a5719570636582406260524052764275426451504142b886b564b5b2657264765465824062615260526451502142b886b564b561b5b26521546582615261ba42b886b5b2656582a65264b886b572a5ba85a285b185b18465828152
private theorem box30129_13_gram96_checked : box30129_13_gram96.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram94_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram96_run (by decide +kernel)

def box30129_13_gram94 : Tree 12 := .split 8 0x3210615231203210b294215442b86582 5 8 (-99360185795851) box30129_13_gram95 box30129_13_gram96
private theorem box30129_13_gram94_checked : box30129_13_gram94.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram93_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram94_run box30129_13_gram94_left_eq box30129_13_gram94_right_eq box30129_13_gram95_checked box30129_13_gram96_checked

private def box30129_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram93_right.bind (run row30129Orientation.signs 32 0xb510b065b1848164607360b250b265826482b562b0628152b0528642764250616451612074b942b864b561b560b5b7a572a5b26572a4b1942194b284b75450b26582a482b562b062b052605265426142502164b842b8a4b5a2b5ba852194b284925486b2b482b56242b8b2a5a285b284b482))).map Grid.toRows)
private def box30129_13_gram97_run0 : Option (Grid 12) := box30129_13_gram97_run0Rows.map Grid.ofRows
private theorem box30129_13_gram97_run0_eq : (box30129_13_gram93_right.bind (run row30129Orientation.signs 32 0xb510b065b1848164607360b250b265826482b562b0628152b0528642764250616451612074b942b864b561b560b5b7a572a5b26572a4b1942194b284b75450b26582a482b562b062b052605265426142502164b842b8a4b5a2b5ba852194b284925486b2b482b56242b8b2a5a285b284b482)) = box30129_13_gram97_run0 := by decide +kernel

private def box30129_13_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram97_run0.bind (run row30129Orientation.signs 25 0xb510b065b1848164607360b250b265826482b562b0628152b0528642764250616451612074b942b864b561b560b5b7a572a5))).map Grid.toRows)
private def box30129_13_gram97_run32 : Option (Grid 12) := box30129_13_gram97_run32Rows.map Grid.ofRows
private theorem box30129_13_gram97_run32_eq : (box30129_13_gram97_run0.bind (run row30129Orientation.signs 25 0xb510b065b1848164607360b250b265826482b562b0628152b0528642764250616451612074b942b864b561b560b5b7a572a5)) = box30129_13_gram97_run32 := by decide +kernel

private theorem box30129_13_gram97_run : box30129_13_gram93_right.bind (run row30129Orientation.signs 57 0xb510b065b1848164607360b250b265826482b562b0628152b0528642764250616451612074b942b864b561b560b5b7a572a5b26572a4b1942194b284b75450b26582a482b562b062b052605265426142502164b842b8a4b5a2b5ba852194b284925486b2b482b56242b8b2a5a285b284b482) = box30129_13_gram97_run32 :=
  run_from_eq row30129Orientation.signs 32 25 0xb510b065b1848164607360b250b265826482b562b0628152b0528642764250616451612074b942b864b561b560b5b7a572a5b26572a4b1942194b284b75450b26582a482b562b062b052605265426142502164b842b8a4b5a2b5ba852194b284925486b2b482b56242b8b2a5a285b284b482 box30129_13_gram97_run0_eq (box30129_13_gram97_run32_eq)

def box30129_13_gram97 : Tree 12 := .close 57 0xb510b065b1848164607360b250b265826482b562b0628152b0528642764250616451612074b942b864b561b560b5b7a572a5b26572a4b1942194b284b75450b26582a482b562b062b052605265426142502164b842b8a4b5a2b5ba852194b284925486b2b482b56242b8b2a5a285b284b482
private theorem box30129_13_gram97_checked : box30129_13_gram97.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram93_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram97_run (by decide +kernel)

def box30129_13_gram93 : Tree 12 := .split 3 0x759491544251 2 8 (-122764531558881) box30129_13_gram94 box30129_13_gram97
private theorem box30129_13_gram93_checked : box30129_13_gram93.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram92_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram93_run box30129_13_gram93_left_eq box30129_13_gram93_right_eq box30129_13_gram94_checked box30129_13_gram97_checked

private def box30129_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram92_right.bind (run row30129Orientation.signs 16 0x64b886b260323210b194b284502131203210b48575a4b29421949154a4524251))).map Grid.toRows)
private def box30129_13_gram98_run0 : Option (Grid 12) := box30129_13_gram98_run0Rows.map Grid.ofRows
private theorem box30129_13_gram98_run0_eq : (box30129_13_gram92_right.bind (run row30129Orientation.signs 16 0x64b886b260323210b194b284502131203210b48575a4b29421949154a4524251)) = box30129_13_gram98_run0 := by decide +kernel

private theorem box30129_13_gram98_run : box30129_13_gram92_right.bind (run row30129Orientation.signs 16 0x64b886b260323210b194b284502131203210b48575a4b29421949154a4524251) = box30129_13_gram98_run0 :=
  box30129_13_gram98_run0_eq

private def box30129_13_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram98_run0 0 0 2 8 (-122764531558881) false).map Grid.toRows)
private def box30129_13_gram98_left : Option (Grid 12) := box30129_13_gram98_leftRows.map Grid.ofRows
private theorem box30129_13_gram98_left_eq : splitChild? row30129Orientation.signs box30129_13_gram98_run0 0 0 2 8 (-122764531558881) false = box30129_13_gram98_left := by decide +kernel

private def box30129_13_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram98_run0 0 0 2 8 (-122764531558881) true).map Grid.toRows)
private def box30129_13_gram98_right : Option (Grid 12) := box30129_13_gram98_rightRows.map Grid.ofRows
private theorem box30129_13_gram98_right_eq : splitChild? row30129Orientation.signs box30129_13_gram98_run0 0 0 2 8 (-122764531558881) true = box30129_13_gram98_right := by decide +kernel

private def box30129_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram98_left.bind (run row30129Orientation.signs 32 0x7630761061b560b57195b194507475647654b0547054716370636582b482b062406261524052864276426042504250b1645160514051723061203120321042b864b561b560b5b26571a4b194b05470636582b482b562b0624062605276426542504250b1645140515021312061ba42b8a6b564b5ba85b26572a42194b28486b26582b562b062a4526152b052a6426142504242b864b572a5a285b265b28486b2a6826582))).map Grid.toRows)
private def box30129_13_gram99_run0 : Option (Grid 12) := box30129_13_gram99_run0Rows.map Grid.ofRows
private theorem box30129_13_gram99_run0_eq : (box30129_13_gram98_left.bind (run row30129Orientation.signs 32 0x7630761061b560b57195b194507475647654b0547054716370636582b482b062406261524052864276426042504250b1645160514051723061203120321042b864b561b560b5b26571a4b194b05470636582b482b562b0624062605276426542504250b1645140515021312061ba42b8a6b564b5ba85b26572a42194b28486b26582b562b062a4526152b052a6426142504242b864b572a5a285b265b28486b2a6826582)) = box30129_13_gram99_run0 := by decide +kernel

private def box30129_13_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram99_run0.bind (run row30129Orientation.signs 32 0x7630761061b560b57195b194507475647654b0547054716370636582b482b062406261524052864276426042504250b1645160514051723061203120321042b864b561b560b5b26571a4b194b05470636582b482b562b0624062605276426542504250b1))).map Grid.toRows)
private def box30129_13_gram99_run32 : Option (Grid 12) := box30129_13_gram99_run32Rows.map Grid.ofRows
private theorem box30129_13_gram99_run32_eq : (box30129_13_gram99_run0.bind (run row30129Orientation.signs 32 0x7630761061b560b57195b194507475647654b0547054716370636582b482b062406261524052864276426042504250b1645160514051723061203120321042b864b561b560b5b26571a4b194b05470636582b482b562b0624062605276426542504250b1)) = box30129_13_gram99_run32 := by decide +kernel

private def box30129_13_gram99_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram99_run32.bind (run row30129Orientation.signs 18 0x7630761061b560b57195b194507475647654b0547054716370636582b482b06240626152))).map Grid.toRows)
private def box30129_13_gram99_run64 : Option (Grid 12) := box30129_13_gram99_run64Rows.map Grid.ofRows
private theorem box30129_13_gram99_run64_eq : (box30129_13_gram99_run32.bind (run row30129Orientation.signs 18 0x7630761061b560b57195b194507475647654b0547054716370636582b482b06240626152)) = box30129_13_gram99_run64 := by decide +kernel

private theorem box30129_13_gram99_run : box30129_13_gram98_left.bind (run row30129Orientation.signs 82 0x7630761061b560b57195b194507475647654b0547054716370636582b482b062406261524052864276426042504250b1645160514051723061203120321042b864b561b560b5b26571a4b194b05470636582b482b562b0624062605276426542504250b1645140515021312061ba42b8a6b564b5ba85b26572a42194b28486b26582b562b062a4526152b052a6426142504242b864b572a5a285b265b28486b2a6826582) = box30129_13_gram99_run64 :=
  run_from_eq row30129Orientation.signs 32 50 0x7630761061b560b57195b194507475647654b0547054716370636582b482b062406261524052864276426042504250b1645160514051723061203120321042b864b561b560b5b26571a4b194b05470636582b482b562b0624062605276426542504250b1645140515021312061ba42b8a6b564b5ba85b26572a42194b28486b26582b562b062a4526152b052a6426142504242b864b572a5a285b265b28486b2a6826582 box30129_13_gram99_run0_eq (run_from_eq row30129Orientation.signs 32 18 0x7630761061b560b57195b194507475647654b0547054716370636582b482b062406261524052864276426042504250b1645160514051723061203120321042b864b561b560b5b26571a4b194b05470636582b482b562b0624062605276426542504250b1 box30129_13_gram99_run32_eq (box30129_13_gram99_run64_eq))

def box30129_13_gram99 : Tree 12 := .close 82 0x7630761061b560b57195b194507475647654b0547054716370636582b482b062406261524052864276426042504250b1645160514051723061203120321042b864b561b560b5b26571a4b194b05470636582b482b562b0624062605276426542504250b1645140515021312061ba42b8a6b564b5ba85b26572a42194b28486b26582b562b062a4526152b052a6426142504242b864b572a5a285b265b28486b2a6826582
private theorem box30129_13_gram99_checked : box30129_13_gram99.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram98_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram99_run (by decide +kernel)

private def box30129_13_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram98_right.bind (run row30129Orientation.signs 32 0x80a5a07470547063a0b250b2a482b062a06280624062b0526052405286427642654250b1645161ba42b8a6b564b5a2b5a685b26572a4b194b28486b2ba826582b482a482b562b0626152b05242b8a2b5b2a572a5a285b28486b2a6826582))).map Grid.toRows)
private def box30129_13_gram100_run0 : Option (Grid 12) := box30129_13_gram100_run0Rows.map Grid.ofRows
private theorem box30129_13_gram100_run0_eq : (box30129_13_gram98_right.bind (run row30129Orientation.signs 32 0x80a5a07470547063a0b250b2a482b062a06280624062b0526052405286427642654250b1645161ba42b8a6b564b5a2b5a685b26572a4b194b28486b2ba826582b482a482b562b0626152b05242b8a2b5b2a572a5a285b28486b2a6826582)) = box30129_13_gram100_run0 := by decide +kernel

private def box30129_13_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram100_run0.bind (run row30129Orientation.signs 15 0x80a5a07470547063a0b250b2a482b062a06280624062b052605240528642))).map Grid.toRows)
private def box30129_13_gram100_run32 : Option (Grid 12) := box30129_13_gram100_run32Rows.map Grid.ofRows
private theorem box30129_13_gram100_run32_eq : (box30129_13_gram100_run0.bind (run row30129Orientation.signs 15 0x80a5a07470547063a0b250b2a482b062a06280624062b052605240528642)) = box30129_13_gram100_run32 := by decide +kernel

private theorem box30129_13_gram100_run : box30129_13_gram98_right.bind (run row30129Orientation.signs 47 0x80a5a07470547063a0b250b2a482b062a06280624062b0526052405286427642654250b1645161ba42b8a6b564b5a2b5a685b26572a4b194b28486b2ba826582b482a482b562b0626152b05242b8a2b5b2a572a5a285b28486b2a6826582) = box30129_13_gram100_run32 :=
  run_from_eq row30129Orientation.signs 32 15 0x80a5a07470547063a0b250b2a482b062a06280624062b0526052405286427642654250b1645161ba42b8a6b564b5a2b5a685b26572a4b194b28486b2ba826582b482a482b562b0626152b05242b8a2b5b2a572a5a285b28486b2a6826582 box30129_13_gram100_run0_eq (box30129_13_gram100_run32_eq)

def box30129_13_gram100 : Tree 12 := .close 47 0x80a5a07470547063a0b250b2a482b062a06280624062b0526052405286427642654250b1645161ba42b8a6b564b5a2b5a685b26572a4b194b28486b2ba826582b482a482b562b0626152b05242b8a2b5b2a572a5a285b28486b2a6826582
private theorem box30129_13_gram100_checked : box30129_13_gram100.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram98_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram100_run (by decide +kernel)

def box30129_13_gram98 : Tree 12 := .split 16 0x64b886b260323210b194b284502131203210b48575a4b29421949154a4524251 2 8 (-122764531558881) box30129_13_gram99 box30129_13_gram100
private theorem box30129_13_gram98_checked : box30129_13_gram98.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram92_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram98_run box30129_13_gram98_left_eq box30129_13_gram98_right_eq box30129_13_gram99_checked box30129_13_gram100_checked

def box30129_13_gram92 : Tree 12 := .split 4 0x42b8b2a5a285b185 4 5 (95829129543431) box30129_13_gram93 box30129_13_gram98
private theorem box30129_13_gram92_checked : box30129_13_gram92.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram90_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram92_run box30129_13_gram92_left_eq box30129_13_gram92_right_eq box30129_13_gram93_checked box30129_13_gram98_checked

def box30129_13_gram90 : Tree 12 := .split 4 0xb2944251219442b8 5 8 (-112154747085334) box30129_13_gram91 box30129_13_gram92
private theorem box30129_13_gram90_checked : box30129_13_gram90.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram89_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram90_run box30129_13_gram90_left_eq box30129_13_gram90_right_eq box30129_13_gram91_checked box30129_13_gram92_checked

private def box30129_13_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram89_right.bind (run row30129Orientation.signs 26 0x5241542142b882b5b2652194b284b582658242b882b5b2a5a285b28486b285b242b882b5b284425142b82194b28442b8b2a5a285))).map Grid.toRows)
private def box30129_13_gram101_run0 : Option (Grid 12) := box30129_13_gram101_run0Rows.map Grid.ofRows
private theorem box30129_13_gram101_run0_eq : (box30129_13_gram89_right.bind (run row30129Orientation.signs 26 0x5241542142b882b5b2652194b284b582658242b882b5b2a5a285b28486b285b242b882b5b284425142b82194b28442b8b2a5a285)) = box30129_13_gram101_run0 := by decide +kernel

private theorem box30129_13_gram101_run : box30129_13_gram89_right.bind (run row30129Orientation.signs 26 0x5241542142b882b5b2652194b284b582658242b882b5b2a5a285b28486b285b242b882b5b284425142b82194b28442b8b2a5a285) = box30129_13_gram101_run0 :=
  box30129_13_gram101_run0_eq

def box30129_13_gram101 : Tree 12 := .close 26 0x5241542142b882b5b2652194b284b582658242b882b5b2a5a285b28486b285b242b882b5b284425142b82194b28442b8b2a5a285
private theorem box30129_13_gram101_checked : box30129_13_gram101.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram89_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram101_run (by decide +kernel)

def box30129_13_gram89 : Tree 12 := .split 5 0x4251219442b8b4859154 2 8 (-105525440703542) box30129_13_gram90 box30129_13_gram101
private theorem box30129_13_gram89_checked : box30129_13_gram89.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram83_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram89_run box30129_13_gram89_left_eq box30129_13_gram89_right_eq box30129_13_gram90_checked box30129_13_gram101_checked

def box30129_13_gram83 : Tree 12 := .split 5 0xb2a5a28585ba86b5ba85 4 5 (74447340409643) box30129_13_gram84 box30129_13_gram89
theorem box30129_13_gram83_checked : box30129_13_gram83.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram82_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram83_run box30129_13_gram83_left_eq box30129_13_gram83_right_eq box30129_13_gram84_checked box30129_13_gram89_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
