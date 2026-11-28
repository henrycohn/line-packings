module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box06.Bounds

/-! # Gram checks for row 27919 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram0_left.bind (run row27919Orientation.signs 7 0x321021b5b175b28771b5b7818271))).map Grid.toRows)
private def box27919_6_gram1_run0 : Option (Grid 12) := box27919_6_gram1_run0Rows.map Grid.ofRows
private theorem box27919_6_gram1_run0_eq : (box27919_6_gram0_left.bind (run row27919Orientation.signs 7 0x321021b5b175b28771b5b7818271)) = box27919_6_gram1_run0 := by decide +kernel

private theorem box27919_6_gram1_run : box27919_6_gram0_left.bind (run row27919Orientation.signs 7 0x321021b5b175b28771b5b7818271) = box27919_6_gram1_run0 :=
  box27919_6_gram1_run0_eq

private def box27919_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram1_run0 0 0 3 7 (81550258884179) false).map Grid.toRows)
private def box27919_6_gram1_left : Option (Grid 12) := box27919_6_gram1_leftRows.map Grid.ofRows
private theorem box27919_6_gram1_left_eq : splitChild? row27919Orientation.signs box27919_6_gram1_run0 0 0 3 7 (81550258884179) false = box27919_6_gram1_left := by decide +kernel

private def box27919_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram1_run0 0 0 3 7 (81550258884179) true).map Grid.toRows)
private def box27919_6_gram1_right : Option (Grid 12) := box27919_6_gram1_rightRows.map Grid.ofRows
private theorem box27919_6_gram1_right_eq : splitChild? row27919Orientation.signs box27919_6_gram1_run0 0 0 3 7 (81550258884179) true = box27919_6_gram1_right := by decide +kernel

private theorem box27919_6_gram2_run : box27919_6_gram1_left.bind (run row27919Orientation.signs 0 0x0) = box27919_6_gram1_left :=
  run_from_zero row27919Orientation.signs 0 box27919_6_gram1_left

private def box27919_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram1_left 0 0 1 7 (-149989227735983) false).map Grid.toRows)
private def box27919_6_gram2_left : Option (Grid 12) := box27919_6_gram2_leftRows.map Grid.ofRows
private theorem box27919_6_gram2_left_eq : splitChild? row27919Orientation.signs box27919_6_gram1_left 0 0 1 7 (-149989227735983) false = box27919_6_gram2_left := by decide +kernel

private def box27919_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram1_left 0 0 1 7 (-149989227735983) true).map Grid.toRows)
private def box27919_6_gram2_right : Option (Grid 12) := box27919_6_gram2_rightRows.map Grid.ofRows
private theorem box27919_6_gram2_right_eq : splitChild? row27919Orientation.signs box27919_6_gram1_left 0 0 1 7 (-149989227735983) true = box27919_6_gram2_right := by decide +kernel

private def box27919_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram2_left.bind (run row27919Orientation.signs 2 0x80628271))).map Grid.toRows)
private def box27919_6_gram3_run0 : Option (Grid 12) := box27919_6_gram3_run0Rows.map Grid.ofRows
private theorem box27919_6_gram3_run0_eq : (box27919_6_gram2_left.bind (run row27919Orientation.signs 2 0x80628271)) = box27919_6_gram3_run0 := by decide +kernel

private theorem box27919_6_gram3_run : box27919_6_gram2_left.bind (run row27919Orientation.signs 2 0x80628271) = box27919_6_gram3_run0 :=
  box27919_6_gram3_run0_eq

def box27919_6_gram3 : Tree 12 := .close 2 0x80628271
private theorem box27919_6_gram3_checked : box27919_6_gram3.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box27919_6_gram3_run (by decide +kernel)

private def box27919_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram2_right.bind (run row27919Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27919_6_gram4_run0 : Option (Grid 12) := box27919_6_gram4_run0Rows.map Grid.ofRows
private theorem box27919_6_gram4_run0_eq : (box27919_6_gram2_right.bind (run row27919Orientation.signs 1 0x5471)) = box27919_6_gram4_run0 := by decide +kernel

private theorem box27919_6_gram4_run : box27919_6_gram2_right.bind (run row27919Orientation.signs 1 0x5471) = box27919_6_gram4_run0 :=
  box27919_6_gram4_run0_eq

private def box27919_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram4_run0 0 0 3 7 (50807183485078) false).map Grid.toRows)
private def box27919_6_gram4_left : Option (Grid 12) := box27919_6_gram4_leftRows.map Grid.ofRows
private theorem box27919_6_gram4_left_eq : splitChild? row27919Orientation.signs box27919_6_gram4_run0 0 0 3 7 (50807183485078) false = box27919_6_gram4_left := by decide +kernel

private def box27919_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram4_run0 0 0 3 7 (50807183485078) true).map Grid.toRows)
private def box27919_6_gram4_right : Option (Grid 12) := box27919_6_gram4_rightRows.map Grid.ofRows
private theorem box27919_6_gram4_right_eq : splitChild? row27919Orientation.signs box27919_6_gram4_run0 0 0 3 7 (50807183485078) true = box27919_6_gram4_right := by decide +kernel

private def box27919_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram4_left.bind (run row27919Orientation.signs 2 0x43505021))).map Grid.toRows)
private def box27919_6_gram5_run0 : Option (Grid 12) := box27919_6_gram5_run0Rows.map Grid.ofRows
private theorem box27919_6_gram5_run0_eq : (box27919_6_gram4_left.bind (run row27919Orientation.signs 2 0x43505021)) = box27919_6_gram5_run0 := by decide +kernel

private theorem box27919_6_gram5_run : box27919_6_gram4_left.bind (run row27919Orientation.signs 2 0x43505021) = box27919_6_gram5_run0 :=
  box27919_6_gram5_run0_eq

private def box27919_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram5_run0 0 0 1 7 (-131604124511247) false).map Grid.toRows)
private def box27919_6_gram5_left : Option (Grid 12) := box27919_6_gram5_leftRows.map Grid.ofRows
private theorem box27919_6_gram5_left_eq : splitChild? row27919Orientation.signs box27919_6_gram5_run0 0 0 1 7 (-131604124511247) false = box27919_6_gram5_left := by decide +kernel

private def box27919_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram5_run0 0 0 1 7 (-131604124511247) true).map Grid.toRows)
private def box27919_6_gram5_right : Option (Grid 12) := box27919_6_gram5_rightRows.map Grid.ofRows
private theorem box27919_6_gram5_right_eq : splitChild? row27919Orientation.signs box27919_6_gram5_run0 0 0 1 7 (-131604124511247) true = box27919_6_gram5_right := by decide +kernel

private def box27919_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram5_left.bind (run row27919Orientation.signs 32 0x63b964a960739653763294509740632063b99073607396537632b3215321945097406320321063b961b56485907360739753965365b2b352763250414031632063b952876073965360b24350974021306320321063b9607397539653763282b1b051405150414031b32153215021945043502130321063b9965360b2b352635250212130321063b952879653905365b2b352635282b1b05150414031b321532143502130321063b9528796b265b2b35282b14051504192534031b32153215021435021306320321085b7b287528792b6605282b1b751b4514251854150412130321076b8b28721b5b17585b2b78154714371827132717031))).map Grid.toRows)
private def box27919_6_gram6_run0 : Option (Grid 12) := box27919_6_gram6_run0Rows.map Grid.ofRows
private theorem box27919_6_gram6_run0_eq : (box27919_6_gram5_left.bind (run row27919Orientation.signs 32 0x63b964a960739653763294509740632063b99073607396537632b3215321945097406320321063b961b56485907360739753965365b2b352763250414031632063b952876073965360b24350974021306320321063b9607397539653763282b1b051405150414031b32153215021945043502130321063b9965360b2b352635250212130321063b952879653905365b2b352635282b1b05150414031b321532143502130321063b9528796b265b2b35282b14051504192534031b32153215021435021306320321085b7b287528792b6605282b1b751b4514251854150412130321076b8b28721b5b17585b2b78154714371827132717031)) = box27919_6_gram6_run0 := by decide +kernel

private def box27919_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram6_run0.bind (run row27919Orientation.signs 32 0x63b964a960739653763294509740632063b99073607396537632b3215321945097406320321063b961b56485907360739753965365b2b352763250414031632063b952876073965360b24350974021306320321063b9607397539653763282b1b051405150414031b32153215021945043502130321063b9965360b2b352635250212130321063b952879653905365b2b352635282b1b05150414031b321532143502130321063b9528796b265b2b35282b1405150419253))).map Grid.toRows)
private def box27919_6_gram6_run32 : Option (Grid 12) := box27919_6_gram6_run32Rows.map Grid.ofRows
private theorem box27919_6_gram6_run32_eq : (box27919_6_gram6_run0.bind (run row27919Orientation.signs 32 0x63b964a960739653763294509740632063b99073607396537632b3215321945097406320321063b961b56485907360739753965365b2b352763250414031632063b952876073965360b24350974021306320321063b9607397539653763282b1b051405150414031b32153215021945043502130321063b9965360b2b352635250212130321063b952879653905365b2b352635282b1b05150414031b321532143502130321063b9528796b265b2b35282b1405150419253)) = box27919_6_gram6_run32 := by decide +kernel

private def box27919_6_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram6_run32.bind (run row27919Orientation.signs 32 0x63b964a960739653763294509740632063b99073607396537632b3215321945097406320321063b961b56485907360739753965365b2b352763250414031632063b952876073965360b24350974021306320321063b9607397539653763282b1b051405150414031b32153215021945043502130321063b9))).map Grid.toRows)
private def box27919_6_gram6_run64 : Option (Grid 12) := box27919_6_gram6_run64Rows.map Grid.ofRows
private theorem box27919_6_gram6_run64_eq : (box27919_6_gram6_run32.bind (run row27919Orientation.signs 32 0x63b964a960739653763294509740632063b99073607396537632b3215321945097406320321063b961b56485907360739753965365b2b352763250414031632063b952876073965360b24350974021306320321063b9607397539653763282b1b051405150414031b32153215021945043502130321063b9)) = box27919_6_gram6_run64 := by decide +kernel

private def box27919_6_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram6_run64.bind (run row27919Orientation.signs 28 0x63b964a960739653763294509740632063b99073607396537632b3215321945097406320321063b961b56485907360739753965365b2b352))).map Grid.toRows)
private def box27919_6_gram6_run96 : Option (Grid 12) := box27919_6_gram6_run96Rows.map Grid.ofRows
private theorem box27919_6_gram6_run96_eq : (box27919_6_gram6_run64.bind (run row27919Orientation.signs 28 0x63b964a960739653763294509740632063b99073607396537632b3215321945097406320321063b961b56485907360739753965365b2b352)) = box27919_6_gram6_run96 := by decide +kernel

private theorem box27919_6_gram6_run : box27919_6_gram5_left.bind (run row27919Orientation.signs 124 0x63b964a960739653763294509740632063b99073607396537632b3215321945097406320321063b961b56485907360739753965365b2b352763250414031632063b952876073965360b24350974021306320321063b9607397539653763282b1b051405150414031b32153215021945043502130321063b9965360b2b352635250212130321063b952879653905365b2b352635282b1b05150414031b321532143502130321063b9528796b265b2b35282b14051504192534031b32153215021435021306320321085b7b287528792b6605282b1b751b4514251854150412130321076b8b28721b5b17585b2b78154714371827132717031) = box27919_6_gram6_run96 :=
  run_from_eq row27919Orientation.signs 32 92 0x63b964a960739653763294509740632063b99073607396537632b3215321945097406320321063b961b56485907360739753965365b2b352763250414031632063b952876073965360b24350974021306320321063b9607397539653763282b1b051405150414031b32153215021945043502130321063b9965360b2b352635250212130321063b952879653905365b2b352635282b1b05150414031b321532143502130321063b9528796b265b2b35282b14051504192534031b32153215021435021306320321085b7b287528792b6605282b1b751b4514251854150412130321076b8b28721b5b17585b2b78154714371827132717031 box27919_6_gram6_run0_eq (run_from_eq row27919Orientation.signs 32 60 0x63b964a960739653763294509740632063b99073607396537632b3215321945097406320321063b961b56485907360739753965365b2b352763250414031632063b952876073965360b24350974021306320321063b9607397539653763282b1b051405150414031b32153215021945043502130321063b9965360b2b352635250212130321063b952879653905365b2b352635282b1b05150414031b321532143502130321063b9528796b265b2b35282b1405150419253 box27919_6_gram6_run32_eq (run_from_eq row27919Orientation.signs 32 28 0x63b964a960739653763294509740632063b99073607396537632b3215321945097406320321063b961b56485907360739753965365b2b352763250414031632063b952876073965360b24350974021306320321063b9607397539653763282b1b051405150414031b32153215021945043502130321063b9 box27919_6_gram6_run64_eq (box27919_6_gram6_run96_eq)))

private def box27919_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram6_run96 0 0 3 7 (35435645785528) false).map Grid.toRows)
private def box27919_6_gram6_left : Option (Grid 12) := box27919_6_gram6_leftRows.map Grid.ofRows
private theorem box27919_6_gram6_left_eq : splitChild? row27919Orientation.signs box27919_6_gram6_run96 0 0 3 7 (35435645785528) false = box27919_6_gram6_left := by decide +kernel

private def box27919_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram6_run96 0 0 3 7 (35435645785528) true).map Grid.toRows)
private def box27919_6_gram6_right : Option (Grid 12) := box27919_6_gram6_rightRows.map Grid.ofRows
private theorem box27919_6_gram6_right_eq : splitChild? row27919Orientation.signs box27919_6_gram6_run96 0 0 3 7 (35435645785528) true = box27919_6_gram6_right := by decide +kernel

private def box27919_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram6_left.bind (run row27919Orientation.signs 32 0x943143b994a696a4967391b2763264b1b4909450974063b964a992b696a496739073b052763264b14031b49094509740632063b964a961749673b07390736073507397537632437170316320))).map Grid.toRows)
private def box27919_6_gram7_run0 : Option (Grid 12) := box27919_6_gram7_run0Rows.map Grid.ofRows
private theorem box27919_6_gram7_run0_eq : (box27919_6_gram6_left.bind (run row27919Orientation.signs 32 0x943143b994a696a4967391b2763264b1b4909450974063b964a992b696a496739073b052763264b14031b49094509740632063b964a961749673b07390736073507397537632437170316320)) = box27919_6_gram7_run0 := by decide +kernel

private def box27919_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram7_run0.bind (run row27919Orientation.signs 6 0x943143b994a696a4967391b2))).map Grid.toRows)
private def box27919_6_gram7_run32 : Option (Grid 12) := box27919_6_gram7_run32Rows.map Grid.ofRows
private theorem box27919_6_gram7_run32_eq : (box27919_6_gram7_run0.bind (run row27919Orientation.signs 6 0x943143b994a696a4967391b2)) = box27919_6_gram7_run32 := by decide +kernel

private theorem box27919_6_gram7_run : box27919_6_gram6_left.bind (run row27919Orientation.signs 38 0x943143b994a696a4967391b2763264b1b4909450974063b964a992b696a496739073b052763264b14031b49094509740632063b964a961749673b07390736073507397537632437170316320) = box27919_6_gram7_run32 :=
  run_from_eq row27919Orientation.signs 32 6 0x943143b994a696a4967391b2763264b1b4909450974063b964a992b696a496739073b052763264b14031b49094509740632063b964a961749673b07390736073507397537632437170316320 box27919_6_gram7_run0_eq (box27919_6_gram7_run32_eq)

def box27919_6_gram7 : Tree 12 := .close 38 0x943143b994a696a4967391b2763264b1b4909450974063b964a992b696a496739073b052763264b14031b49094509740632063b964a961749673b07390736073507397537632437170316320
private theorem box27919_6_gram7_checked : box27919_6_gram7.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box27919_6_gram7_run (by decide +kernel)

private def box27919_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram6_right.bind (run row27919Orientation.signs 32 0x5396639596a465739653945395b265b24372645263527632653242b1b2815321b4902130321063b964a95287648581759673857382732173b073907397537053b35276324371327170316320))).map Grid.toRows)
private def box27919_6_gram8_run0 : Option (Grid 12) := box27919_6_gram8_run0Rows.map Grid.ofRows
private theorem box27919_6_gram8_run0_eq : (box27919_6_gram6_right.bind (run row27919Orientation.signs 32 0x5396639596a465739653945395b265b24372645263527632653242b1b2815321b4902130321063b964a95287648581759673857382732173b073907397537053b35276324371327170316320)) = box27919_6_gram8_run0 := by decide +kernel

private def box27919_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram8_run0.bind (run row27919Orientation.signs 6 0x5396639596a4657396539453))).map Grid.toRows)
private def box27919_6_gram8_run32 : Option (Grid 12) := box27919_6_gram8_run32Rows.map Grid.ofRows
private theorem box27919_6_gram8_run32_eq : (box27919_6_gram8_run0.bind (run row27919Orientation.signs 6 0x5396639596a4657396539453)) = box27919_6_gram8_run32 := by decide +kernel

private theorem box27919_6_gram8_run : box27919_6_gram6_right.bind (run row27919Orientation.signs 38 0x5396639596a465739653945395b265b24372645263527632653242b1b2815321b4902130321063b964a95287648581759673857382732173b073907397537053b35276324371327170316320) = box27919_6_gram8_run32 :=
  run_from_eq row27919Orientation.signs 32 6 0x5396639596a465739653945395b265b24372645263527632653242b1b2815321b4902130321063b964a95287648581759673857382732173b073907397537053b35276324371327170316320 box27919_6_gram8_run0_eq (box27919_6_gram8_run32_eq)

def box27919_6_gram8 : Tree 12 := .close 38 0x5396639596a465739653945395b265b24372645263527632653242b1b2815321b4902130321063b964a95287648581759673857382732173b073907397537053b35276324371327170316320
private theorem box27919_6_gram8_checked : box27919_6_gram8.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box27919_6_gram8_run (by decide +kernel)

def box27919_6_gram6 : Tree 12 := .split 124 0x63b964a960739653763294509740632063b99073607396537632b3215321945097406320321063b961b56485907360739753965365b2b352763250414031632063b952876073965360b24350974021306320321063b9607397539653763282b1b051405150414031b32153215021945043502130321063b9965360b2b352635250212130321063b952879653905365b2b352635282b1b05150414031b321532143502130321063b9528796b265b2b35282b14051504192534031b32153215021435021306320321085b7b287528792b6605282b1b751b4514251854150412130321076b8b28721b5b17585b2b78154714371827132717031 3 7 (35435645785528) box27919_6_gram7 box27919_6_gram8
private theorem box27919_6_gram6_checked : box27919_6_gram6.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box27919_6_gram6_run box27919_6_gram6_left_eq box27919_6_gram6_right_eq box27919_6_gram7_checked box27919_6_gram8_checked

private def box27919_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram5_right.bind (run row27919Orientation.signs 6 0x905353415041945054714371))).map Grid.toRows)
private def box27919_6_gram9_run0 : Option (Grid 12) := box27919_6_gram9_run0Rows.map Grid.ofRows
private theorem box27919_6_gram9_run0_eq : (box27919_6_gram5_right.bind (run row27919Orientation.signs 6 0x905353415041945054714371)) = box27919_6_gram9_run0 := by decide +kernel

private theorem box27919_6_gram9_run : box27919_6_gram5_right.bind (run row27919Orientation.signs 6 0x905353415041945054714371) = box27919_6_gram9_run0 :=
  box27919_6_gram9_run0_eq

private def box27919_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram9_run0 0 0 3 7 (35435645785528) false).map Grid.toRows)
private def box27919_6_gram9_left : Option (Grid 12) := box27919_6_gram9_leftRows.map Grid.ofRows
private theorem box27919_6_gram9_left_eq : splitChild? row27919Orientation.signs box27919_6_gram9_run0 0 0 3 7 (35435645785528) false = box27919_6_gram9_left := by decide +kernel

private def box27919_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram9_run0 0 0 3 7 (35435645785528) true).map Grid.toRows)
private def box27919_6_gram9_right : Option (Grid 12) := box27919_6_gram9_rightRows.map Grid.ofRows
private theorem box27919_6_gram9_right_eq : splitChild? row27919Orientation.signs box27919_6_gram9_run0 0 0 3 7 (35435645785528) true = box27919_6_gram9_right := by decide +kernel

private def box27919_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram9_left.bind (run row27919Orientation.signs 32 0x974061a996b7a17452739173217390739753a2b1a79197403210a17491732173a79153414031974032104375a19491732173907397539453534140319740321043752173907397539453534140319740437553414031437553419753945343717031))).map Grid.toRows)
private def box27919_6_gram10_run0 : Option (Grid 12) := box27919_6_gram10_run0Rows.map Grid.ofRows
private theorem box27919_6_gram10_run0_eq : (box27919_6_gram9_left.bind (run row27919Orientation.signs 32 0x974061a996b7a17452739173217390739753a2b1a79197403210a17491732173a79153414031974032104375a19491732173907397539453534140319740321043752173907397539453534140319740437553414031437553419753945343717031)) = box27919_6_gram10_run0 := by decide +kernel

private def box27919_6_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram10_run0.bind (run row27919Orientation.signs 17 0x974061a996b7a17452739173217390739753a2b1a79197403210a17491732173a791))).map Grid.toRows)
private def box27919_6_gram10_run32 : Option (Grid 12) := box27919_6_gram10_run32Rows.map Grid.ofRows
private theorem box27919_6_gram10_run32_eq : (box27919_6_gram10_run0.bind (run row27919Orientation.signs 17 0x974061a996b7a17452739173217390739753a2b1a79197403210a17491732173a791)) = box27919_6_gram10_run32 := by decide +kernel

private theorem box27919_6_gram10_run : box27919_6_gram9_left.bind (run row27919Orientation.signs 49 0x974061a996b7a17452739173217390739753a2b1a79197403210a17491732173a79153414031974032104375a19491732173907397539453534140319740321043752173907397539453534140319740437553414031437553419753945343717031) = box27919_6_gram10_run32 :=
  run_from_eq row27919Orientation.signs 32 17 0x974061a996b7a17452739173217390739753a2b1a79197403210a17491732173a79153414031974032104375a19491732173907397539453534140319740321043752173907397539453534140319740437553414031437553419753945343717031 box27919_6_gram10_run0_eq (box27919_6_gram10_run32_eq)

private def box27919_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram10_run32 0 0 1 7 (-122411572898879) false).map Grid.toRows)
private def box27919_6_gram10_left : Option (Grid 12) := box27919_6_gram10_leftRows.map Grid.ofRows
private theorem box27919_6_gram10_left_eq : splitChild? row27919Orientation.signs box27919_6_gram10_run32 0 0 1 7 (-122411572898879) false = box27919_6_gram10_left := by decide +kernel

private def box27919_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram10_run32 0 0 1 7 (-122411572898879) true).map Grid.toRows)
private def box27919_6_gram10_right : Option (Grid 12) := box27919_6_gram10_rightRows.map Grid.ofRows
private theorem box27919_6_gram10_right_eq : splitChild? row27919Orientation.signs box27919_6_gram10_run32 0 0 1 7 (-122411572898879) true = box27919_6_gram10_right := by decide +kernel

private def box27919_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram10_left.bind (run row27919Orientation.signs 32 0xa074a75470a3a763a56365b2a0625341a2314031a7402130a3b963b96387b2a6b3754375a574a17452736073a763965365b2a062b3526052a791768153415041a231a0314031ba2132702130321063b961a996b76387b28721b5a395b375b175a394a574a174527391739143b352a791b7817681547143718271327170313210))).map Grid.toRows)
private def box27919_6_gram11_run0 : Option (Grid 12) := box27919_6_gram11_run0Rows.map Grid.ofRows
private theorem box27919_6_gram11_run0_eq : (box27919_6_gram10_left.bind (run row27919Orientation.signs 32 0xa074a75470a3a763a56365b2a0625341a2314031a7402130a3b963b96387b2a6b3754375a574a17452736073a763965365b2a062b3526052a791768153415041a231a0314031ba2132702130321063b961a996b76387b28721b5a395b375b175a394a574a174527391739143b352a791b7817681547143718271327170313210)) = box27919_6_gram11_run0 := by decide +kernel

private def box27919_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram11_run0.bind (run row27919Orientation.signs 32 0xa074a75470a3a763a56365b2a0625341a2314031a7402130a3b963b96387b2a6b3754375a574a17452736073a763965365b2a062b3526052a791768153415041))).map Grid.toRows)
private def box27919_6_gram11_run32 : Option (Grid 12) := box27919_6_gram11_run32Rows.map Grid.ofRows
private theorem box27919_6_gram11_run32_eq : (box27919_6_gram11_run0.bind (run row27919Orientation.signs 32 0xa074a75470a3a763a56365b2a0625341a2314031a7402130a3b963b96387b2a6b3754375a574a17452736073a763965365b2a062b3526052a791768153415041)) = box27919_6_gram11_run32 := by decide +kernel

private theorem box27919_6_gram11_run : box27919_6_gram10_left.bind (run row27919Orientation.signs 64 0xa074a75470a3a763a56365b2a0625341a2314031a7402130a3b963b96387b2a6b3754375a574a17452736073a763965365b2a062b3526052a791768153415041a231a0314031ba2132702130321063b961a996b76387b28721b5a395b375b175a394a574a174527391739143b352a791b7817681547143718271327170313210) = box27919_6_gram11_run32 :=
  run_from_eq row27919Orientation.signs 32 32 0xa074a75470a3a763a56365b2a0625341a2314031a7402130a3b963b96387b2a6b3754375a574a17452736073a763965365b2a062b3526052a791768153415041a231a0314031ba2132702130321063b961a996b76387b28721b5a395b375b175a394a574a174527391739143b352a791b7817681547143718271327170313210 box27919_6_gram11_run0_eq (box27919_6_gram11_run32_eq)

def box27919_6_gram11 : Tree 12 := .close 64 0xa074a75470a3a763a56365b2a0625341a2314031a7402130a3b963b96387b2a6b3754375a574a17452736073a763965365b2a062b3526052a791768153415041a231a0314031ba2132702130321063b961a996b76387b28721b5a395b375b175a394a574a174527391739143b352a791b7817681547143718271327170313210
private theorem box27919_6_gram11_checked : box27919_6_gram11.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box27919_6_gram11_run (by decide +kernel)

private def box27919_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram10_right.bind (run row27919Orientation.signs 32 0xa972a732973292a132a1a731a231a3212130321021a992a532a5a39592a4a574a1745273917321739753a2539253425342515341a73132709740a395a574a174527390739453a7915471437170313210))).map Grid.toRows)
private def box27919_6_gram12_run0 : Option (Grid 12) := box27919_6_gram12_run0Rows.map Grid.ofRows
private theorem box27919_6_gram12_run0_eq : (box27919_6_gram10_right.bind (run row27919Orientation.signs 32 0xa972a732973292a132a1a731a231a3212130321021a992a532a5a39592a4a574a1745273917321739753a2539253425342515341a73132709740a395a574a174527390739453a7915471437170313210)) = box27919_6_gram12_run0 := by decide +kernel

private def box27919_6_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram12_run0.bind (run row27919Orientation.signs 8 0xa972a732973292a132a1a731a231a321))).map Grid.toRows)
private def box27919_6_gram12_run32 : Option (Grid 12) := box27919_6_gram12_run32Rows.map Grid.ofRows
private theorem box27919_6_gram12_run32_eq : (box27919_6_gram12_run0.bind (run row27919Orientation.signs 8 0xa972a732973292a132a1a731a231a321)) = box27919_6_gram12_run32 := by decide +kernel

private theorem box27919_6_gram12_run : box27919_6_gram10_right.bind (run row27919Orientation.signs 40 0xa972a732973292a132a1a731a231a3212130321021a992a532a5a39592a4a574a1745273917321739753a2539253425342515341a73132709740a395a574a174527390739453a7915471437170313210) = box27919_6_gram12_run32 :=
  run_from_eq row27919Orientation.signs 32 8 0xa972a732973292a132a1a731a231a3212130321021a992a532a5a39592a4a574a1745273917321739753a2539253425342515341a73132709740a395a574a174527390739453a7915471437170313210 box27919_6_gram12_run0_eq (box27919_6_gram12_run32_eq)

def box27919_6_gram12 : Tree 12 := .close 40 0xa972a732973292a132a1a731a231a3212130321021a992a532a5a39592a4a574a1745273917321739753a2539253425342515341a73132709740a395a574a174527390739453a7915471437170313210
private theorem box27919_6_gram12_checked : box27919_6_gram12.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box27919_6_gram12_run (by decide +kernel)

def box27919_6_gram10 : Tree 12 := .split 49 0x974061a996b7a17452739173217390739753a2b1a79197403210a17491732173a79153414031974032104375a19491732173907397539453534140319740321043752173907397539453534140319740437553414031437553419753945343717031 1 7 (-122411572898879) box27919_6_gram11 box27919_6_gram12
private theorem box27919_6_gram10_checked : box27919_6_gram10.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box27919_6_gram10_run box27919_6_gram10_left_eq box27919_6_gram10_right_eq box27919_6_gram11_checked box27919_6_gram12_checked

private def box27919_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram9_right.bind (run row27919Orientation.signs 8 0x82733210213032105273502121303271))).map Grid.toRows)
private def box27919_6_gram13_run0 : Option (Grid 12) := box27919_6_gram13_run0Rows.map Grid.ofRows
private theorem box27919_6_gram13_run0_eq : (box27919_6_gram9_right.bind (run row27919Orientation.signs 8 0x82733210213032105273502121303271)) = box27919_6_gram13_run0 := by decide +kernel

private theorem box27919_6_gram13_run : box27919_6_gram9_right.bind (run row27919Orientation.signs 8 0x82733210213032105273502121303271) = box27919_6_gram13_run0 :=
  box27919_6_gram13_run0_eq

private def box27919_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram13_run0 0 0 1 7 (-122411572898879) false).map Grid.toRows)
private def box27919_6_gram13_left : Option (Grid 12) := box27919_6_gram13_leftRows.map Grid.ofRows
private theorem box27919_6_gram13_left_eq : splitChild? row27919Orientation.signs box27919_6_gram13_run0 0 0 1 7 (-122411572898879) false = box27919_6_gram13_left := by decide +kernel

private def box27919_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram13_run0 0 0 1 7 (-122411572898879) true).map Grid.toRows)
private def box27919_6_gram13_right : Option (Grid 12) := box27919_6_gram13_rightRows.map Grid.ofRows
private theorem box27919_6_gram13_right_eq : splitChild? row27919Orientation.signs box27919_6_gram13_run0 0 0 1 7 (-122411572898879) true = box27919_6_gram13_right := by decide +kernel

private def box27919_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram13_left.bind (run row27919Orientation.signs 32 0x50a4a574a593a372a062a790a7403210a395a295a0955273907392537053a543a0626052a031502197402130321092b6a395a295a19452739173907350739753945392537053a5434051a541534140315021974021303210a394527321739453b28154714371827132717031))).map Grid.toRows)
private def box27919_6_gram14_run0 : Option (Grid 12) := box27919_6_gram14_run0Rows.map Grid.ofRows
private theorem box27919_6_gram14_run0_eq : (box27919_6_gram13_left.bind (run row27919Orientation.signs 32 0x50a4a574a593a372a062a790a7403210a395a295a0955273907392537053a543a0626052a031502197402130321092b6a395a295a19452739173907350739753945392537053a5434051a541534140315021974021303210a394527321739453b28154714371827132717031)) = box27919_6_gram14_run0 := by decide +kernel

private def box27919_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram14_run0.bind (run row27919Orientation.signs 22 0x50a4a574a593a372a062a790a7403210a395a295a0955273907392537053a543a0626052a031502197402130))).map Grid.toRows)
private def box27919_6_gram14_run32 : Option (Grid 12) := box27919_6_gram14_run32Rows.map Grid.ofRows
private theorem box27919_6_gram14_run32_eq : (box27919_6_gram14_run0.bind (run row27919Orientation.signs 22 0x50a4a574a593a372a062a790a7403210a395a295a0955273907392537053a543a0626052a031502197402130)) = box27919_6_gram14_run32 := by decide +kernel

private theorem box27919_6_gram14_run : box27919_6_gram13_left.bind (run row27919Orientation.signs 54 0x50a4a574a593a372a062a790a7403210a395a295a0955273907392537053a543a0626052a031502197402130321092b6a395a295a19452739173907350739753945392537053a5434051a541534140315021974021303210a394527321739453b28154714371827132717031) = box27919_6_gram14_run32 :=
  run_from_eq row27919Orientation.signs 32 22 0x50a4a574a593a372a062a790a7403210a395a295a0955273907392537053a543a0626052a031502197402130321092b6a395a295a19452739173907350739753945392537053a5434051a541534140315021974021303210a394527321739453b28154714371827132717031 box27919_6_gram14_run0_eq (box27919_6_gram14_run32_eq)

def box27919_6_gram14 : Tree 12 := .close 54 0x50a4a574a593a372a062a790a7403210a395a295a0955273907392537053a543a0626052a031502197402130321092b6a395a295a19452739173907350739753945392537053a5434051a541534140315021974021303210a394527321739453b28154714371827132717031
private theorem box27919_6_gram14_checked : box27919_6_gram14.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box27919_6_gram14_run (by decide +kernel)

private def box27919_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram13_right.bind (run row27919Orientation.signs 32 0xa062a231a031213060a732a5a395a0956084a574a17476a264a2a372a062a5328471a790a740a540a39581739073a253a053a543a06260525041a031403197405287a395a295437581758573527390739753a25392534253a54385714251a5418541534140319740a394a194807394539143547143717031))).map Grid.toRows)
private def box27919_6_gram15_run0 : Option (Grid 12) := box27919_6_gram15_run0Rows.map Grid.ofRows
private theorem box27919_6_gram15_run0_eq : (box27919_6_gram13_right.bind (run row27919Orientation.signs 32 0xa062a231a031213060a732a5a395a0956084a574a17476a264a2a372a062a5328471a790a740a540a39581739073a253a053a543a06260525041a031403197405287a395a295437581758573527390739753a25392534253a54385714251a5418541534140319740a394a194807394539143547143717031)) = box27919_6_gram15_run0 := by decide +kernel

private def box27919_6_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram15_run0.bind (run row27919Orientation.signs 28 0xa062a231a031213060a732a5a395a0956084a574a17476a264a2a372a062a5328471a790a740a540a39581739073a253a053a543a0626052))).map Grid.toRows)
private def box27919_6_gram15_run32 : Option (Grid 12) := box27919_6_gram15_run32Rows.map Grid.ofRows
private theorem box27919_6_gram15_run32_eq : (box27919_6_gram15_run0.bind (run row27919Orientation.signs 28 0xa062a231a031213060a732a5a395a0956084a574a17476a264a2a372a062a5328471a790a740a540a39581739073a253a053a543a0626052)) = box27919_6_gram15_run32 := by decide +kernel

private theorem box27919_6_gram15_run : box27919_6_gram13_right.bind (run row27919Orientation.signs 60 0xa062a231a031213060a732a5a395a0956084a574a17476a264a2a372a062a5328471a790a740a540a39581739073a253a053a543a06260525041a031403197405287a395a295437581758573527390739753a25392534253a54385714251a5418541534140319740a394a194807394539143547143717031) = box27919_6_gram15_run32 :=
  run_from_eq row27919Orientation.signs 32 28 0xa062a231a031213060a732a5a395a0956084a574a17476a264a2a372a062a5328471a790a740a540a39581739073a253a053a543a06260525041a031403197405287a395a295437581758573527390739753a25392534253a54385714251a5418541534140319740a394a194807394539143547143717031 box27919_6_gram15_run0_eq (box27919_6_gram15_run32_eq)

def box27919_6_gram15 : Tree 12 := .close 60 0xa062a231a031213060a732a5a395a0956084a574a17476a264a2a372a062a5328471a790a740a540a39581739073a253a053a543a06260525041a031403197405287a395a295437581758573527390739753a25392534253a54385714251a5418541534140319740a394a194807394539143547143717031
private theorem box27919_6_gram15_checked : box27919_6_gram15.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box27919_6_gram15_run (by decide +kernel)

def box27919_6_gram13 : Tree 12 := .split 8 0x82733210213032105273502121303271 1 7 (-122411572898879) box27919_6_gram14 box27919_6_gram15
private theorem box27919_6_gram13_checked : box27919_6_gram13.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box27919_6_gram13_run box27919_6_gram13_left_eq box27919_6_gram13_right_eq box27919_6_gram14_checked box27919_6_gram15_checked

def box27919_6_gram9 : Tree 12 := .split 6 0x905353415041945054714371 3 7 (35435645785528) box27919_6_gram10 box27919_6_gram13
private theorem box27919_6_gram9_checked : box27919_6_gram9.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box27919_6_gram9_run box27919_6_gram9_left_eq box27919_6_gram9_right_eq box27919_6_gram10_checked box27919_6_gram13_checked

def box27919_6_gram5 : Tree 12 := .split 2 0x43505021 1 7 (-131604124511247) box27919_6_gram6 box27919_6_gram9
private theorem box27919_6_gram5_checked : box27919_6_gram5.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box27919_6_gram5_run box27919_6_gram5_left_eq box27919_6_gram5_right_eq box27919_6_gram6_checked box27919_6_gram9_checked

private def box27919_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram4_right.bind (run row27919Orientation.signs 13 0x8521213032105287852121308273321097832130321021733271))).map Grid.toRows)
private def box27919_6_gram16_run0 : Option (Grid 12) := box27919_6_gram16_run0Rows.map Grid.ofRows
private theorem box27919_6_gram16_run0_eq : (box27919_6_gram4_right.bind (run row27919Orientation.signs 13 0x8521213032105287852121308273321097832130321021733271)) = box27919_6_gram16_run0 := by decide +kernel

private theorem box27919_6_gram16_run : box27919_6_gram4_right.bind (run row27919Orientation.signs 13 0x8521213032105287852121308273321097832130321021733271) = box27919_6_gram16_run0 :=
  box27919_6_gram16_run0_eq

private def box27919_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram16_run0 0 0 1 7 (-131604124511247) false).map Grid.toRows)
private def box27919_6_gram16_left : Option (Grid 12) := box27919_6_gram16_leftRows.map Grid.ofRows
private theorem box27919_6_gram16_left_eq : splitChild? row27919Orientation.signs box27919_6_gram16_run0 0 0 1 7 (-131604124511247) false = box27919_6_gram16_left := by decide +kernel

private def box27919_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram16_run0 0 0 1 7 (-131604124511247) true).map Grid.toRows)
private def box27919_6_gram16_right : Option (Grid 12) := box27919_6_gram16_rightRows.map Grid.ofRows
private theorem box27919_6_gram16_right_eq : splitChild? row27919Orientation.signs box27919_6_gram16_run0 0 0 1 7 (-131604124511247) true = box27919_6_gram16_right := by decide +kernel

private def box27919_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram16_left.bind (run row27919Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27919_6_gram17_run0 : Option (Grid 12) := box27919_6_gram17_run0Rows.map Grid.ofRows
private theorem box27919_6_gram17_run0_eq : (box27919_6_gram16_left.bind (run row27919Orientation.signs 1 0x3271)) = box27919_6_gram17_run0 := by decide +kernel

private theorem box27919_6_gram17_run : box27919_6_gram16_left.bind (run row27919Orientation.signs 1 0x3271) = box27919_6_gram17_run0 :=
  box27919_6_gram17_run0_eq

def box27919_6_gram17 : Tree 12 := .close 1 0x3271
private theorem box27919_6_gram17_checked : box27919_6_gram17.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box27919_6_gram17_run (by decide +kernel)

private def box27919_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram16_right.bind (run row27919Orientation.signs 6 0x528785735321528785415471))).map Grid.toRows)
private def box27919_6_gram18_run0 : Option (Grid 12) := box27919_6_gram18_run0Rows.map Grid.ofRows
private theorem box27919_6_gram18_run0_eq : (box27919_6_gram16_right.bind (run row27919Orientation.signs 6 0x528785735321528785415471)) = box27919_6_gram18_run0 := by decide +kernel

private theorem box27919_6_gram18_run : box27919_6_gram16_right.bind (run row27919Orientation.signs 6 0x528785735321528785415471) = box27919_6_gram18_run0 :=
  box27919_6_gram18_run0_eq

private def box27919_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram18_run0 0 0 3 7 (66178721184628) false).map Grid.toRows)
private def box27919_6_gram18_left : Option (Grid 12) := box27919_6_gram18_leftRows.map Grid.ofRows
private theorem box27919_6_gram18_left_eq : splitChild? row27919Orientation.signs box27919_6_gram18_run0 0 0 3 7 (66178721184628) false = box27919_6_gram18_left := by decide +kernel

private def box27919_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram18_run0 0 0 3 7 (66178721184628) true).map Grid.toRows)
private def box27919_6_gram18_right : Option (Grid 12) := box27919_6_gram18_rightRows.map Grid.ofRows
private theorem box27919_6_gram18_right_eq : splitChild? row27919Orientation.signs box27919_6_gram18_run0 0 0 3 7 (66178721184628) true = box27919_6_gram18_right := by decide +kernel

private def box27919_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram18_left.bind (run row27919Orientation.signs 9 0x915281758573925343724251532152878573))).map Grid.toRows)
private def box27919_6_gram19_run0 : Option (Grid 12) := box27919_6_gram19_run0Rows.map Grid.ofRows
private theorem box27919_6_gram19_run0_eq : (box27919_6_gram18_left.bind (run row27919Orientation.signs 9 0x915281758573925343724251532152878573)) = box27919_6_gram19_run0 := by decide +kernel

private theorem box27919_6_gram19_run : box27919_6_gram18_left.bind (run row27919Orientation.signs 9 0x915281758573925343724251532152878573) = box27919_6_gram19_run0 :=
  box27919_6_gram19_run0_eq

private def box27919_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram19_run0 0 0 1 7 (-122411572898879) false).map Grid.toRows)
private def box27919_6_gram19_left : Option (Grid 12) := box27919_6_gram19_leftRows.map Grid.ofRows
private theorem box27919_6_gram19_left_eq : splitChild? row27919Orientation.signs box27919_6_gram19_run0 0 0 1 7 (-122411572898879) false = box27919_6_gram19_left := by decide +kernel

private def box27919_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram19_run0 0 0 1 7 (-122411572898879) true).map Grid.toRows)
private def box27919_6_gram19_right : Option (Grid 12) := box27919_6_gram19_rightRows.map Grid.ofRows
private theorem box27919_6_gram19_right_eq : splitChild? row27919Orientation.signs box27919_6_gram19_run0 0 0 1 7 (-122411572898879) true = box27919_6_gram19_right := by decide +kernel

private def box27919_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram19_left.bind (run row27919Orientation.signs 32 0xa562a5325321213032105287a395a2959253a54365b24372b2814251a54185415321213032105287b1758175a394217394534372b78154714371827142713271))).map Grid.toRows)
private def box27919_6_gram20_run0 : Option (Grid 12) := box27919_6_gram20_run0Rows.map Grid.ofRows
private theorem box27919_6_gram20_run0_eq : (box27919_6_gram19_left.bind (run row27919Orientation.signs 32 0xa562a5325321213032105287a395a2959253a54365b24372b2814251a54185415321213032105287b1758175a394217394534372b78154714371827142713271)) = box27919_6_gram20_run0 := by decide +kernel

private theorem box27919_6_gram20_run : box27919_6_gram19_left.bind (run row27919Orientation.signs 32 0xa562a5325321213032105287a395a2959253a54365b24372b2814251a54185415321213032105287b1758175a394217394534372b78154714371827142713271) = box27919_6_gram20_run0 :=
  box27919_6_gram20_run0_eq

def box27919_6_gram20 : Tree 12 := .close 32 0xa562a5325321213032105287a395a2959253a54365b24372b2814251a54185415321213032105287b1758175a394217394534372b78154714371827142713271
private theorem box27919_6_gram20_checked : box27919_6_gram20.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box27919_6_gram20_run (by decide +kernel)

private def box27919_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram19_right.bind (run row27919Orientation.signs 32 0xa59395a2a592a372a562a532a790a74092a5a395a295a09592a4a2539253a54365b2a0626052a742a0315287a395a29592a485739073507397539453a543b2814251a54185415341a394a19481739453547143717031))).map Grid.toRows)
private def box27919_6_gram21_run0 : Option (Grid 12) := box27919_6_gram21_run0Rows.map Grid.ofRows
private theorem box27919_6_gram21_run0_eq : (box27919_6_gram19_right.bind (run row27919Orientation.signs 32 0xa59395a2a592a372a562a532a790a74092a5a395a295a09592a4a2539253a54365b2a0626052a742a0315287a395a29592a485739073507397539453a543b2814251a54185415341a394a19481739453547143717031)) = box27919_6_gram21_run0 := by decide +kernel

private def box27919_6_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram21_run0.bind (run row27919Orientation.signs 11 0xa59395a2a592a372a562a532a790a74092a5a395a295))).map Grid.toRows)
private def box27919_6_gram21_run32 : Option (Grid 12) := box27919_6_gram21_run32Rows.map Grid.ofRows
private theorem box27919_6_gram21_run32_eq : (box27919_6_gram21_run0.bind (run row27919Orientation.signs 11 0xa59395a2a592a372a562a532a790a74092a5a395a295)) = box27919_6_gram21_run32 := by decide +kernel

private theorem box27919_6_gram21_run : box27919_6_gram19_right.bind (run row27919Orientation.signs 43 0xa59395a2a592a372a562a532a790a74092a5a395a295a09592a4a2539253a54365b2a0626052a742a0315287a395a29592a485739073507397539453a543b2814251a54185415341a394a19481739453547143717031) = box27919_6_gram21_run32 :=
  run_from_eq row27919Orientation.signs 32 11 0xa59395a2a592a372a562a532a790a74092a5a395a295a09592a4a2539253a54365b2a0626052a742a0315287a395a29592a485739073507397539453a543b2814251a54185415341a394a19481739453547143717031 box27919_6_gram21_run0_eq (box27919_6_gram21_run32_eq)

def box27919_6_gram21 : Tree 12 := .close 43 0xa59395a2a592a372a562a532a790a74092a5a395a295a09592a4a2539253a54365b2a0626052a742a0315287a395a29592a485739073507397539453a543b2814251a54185415341a394a19481739453547143717031
private theorem box27919_6_gram21_checked : box27919_6_gram21.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box27919_6_gram21_run (by decide +kernel)

def box27919_6_gram19 : Tree 12 := .split 9 0x915281758573925343724251532152878573 1 7 (-122411572898879) box27919_6_gram20 box27919_6_gram21
private theorem box27919_6_gram19_checked : box27919_6_gram19.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram18_left = true :=
  Tree.checkToFrom_split_eq box27919_6_gram19_run box27919_6_gram19_left_eq box27919_6_gram19_right_eq box27919_6_gram20_checked box27919_6_gram21_checked

private def box27919_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram18_right.bind (run row27919Orientation.signs 29 0xb1929132b2812130321092b682739653925365b26352b1528132b281532121306320812032105287857382732173807360527032503232717031))).map Grid.toRows)
private def box27919_6_gram22_run0 : Option (Grid 12) := box27919_6_gram22_run0Rows.map Grid.ofRows
private theorem box27919_6_gram22_run0_eq : (box27919_6_gram18_right.bind (run row27919Orientation.signs 29 0xb1929132b2812130321092b682739653925365b26352b1528132b281532121306320812032105287857382732173807360527032503232717031)) = box27919_6_gram22_run0 := by decide +kernel

private theorem box27919_6_gram22_run : box27919_6_gram18_right.bind (run row27919Orientation.signs 29 0xb1929132b2812130321092b682739653925365b26352b1528132b281532121306320812032105287857382732173807360527032503232717031) = box27919_6_gram22_run0 :=
  box27919_6_gram22_run0_eq

def box27919_6_gram22 : Tree 12 := .close 29 0xb1929132b2812130321092b682739653925365b26352b1528132b281532121306320812032105287857382732173807360527032503232717031
private theorem box27919_6_gram22_checked : box27919_6_gram22.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box27919_6_gram22_run (by decide +kernel)

def box27919_6_gram18 : Tree 12 := .split 6 0x528785735321528785415471 3 7 (66178721184628) box27919_6_gram19 box27919_6_gram22
private theorem box27919_6_gram18_checked : box27919_6_gram18.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box27919_6_gram18_run box27919_6_gram18_left_eq box27919_6_gram18_right_eq box27919_6_gram19_checked box27919_6_gram22_checked

def box27919_6_gram16 : Tree 12 := .split 13 0x8521213032105287852121308273321097832130321021733271 1 7 (-131604124511247) box27919_6_gram17 box27919_6_gram18
private theorem box27919_6_gram16_checked : box27919_6_gram16.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box27919_6_gram16_run box27919_6_gram16_left_eq box27919_6_gram16_right_eq box27919_6_gram17_checked box27919_6_gram18_checked

def box27919_6_gram4 : Tree 12 := .split 1 0x5471 3 7 (50807183485078) box27919_6_gram5 box27919_6_gram16
private theorem box27919_6_gram4_checked : box27919_6_gram4.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box27919_6_gram4_run box27919_6_gram4_left_eq box27919_6_gram4_right_eq box27919_6_gram5_checked box27919_6_gram16_checked

def box27919_6_gram2 : Tree 12 := .split 0 0x0 1 7 (-149989227735983) box27919_6_gram3 box27919_6_gram4
private theorem box27919_6_gram2_checked : box27919_6_gram2.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box27919_6_gram2_run box27919_6_gram2_left_eq box27919_6_gram2_right_eq box27919_6_gram3_checked box27919_6_gram4_checked

private def box27919_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram1_right.bind (run row27919Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27919_6_gram23_run0 : Option (Grid 12) := box27919_6_gram23_run0Rows.map Grid.ofRows
private theorem box27919_6_gram23_run0_eq : (box27919_6_gram1_right.bind (run row27919Orientation.signs 3 0x321021733271)) = box27919_6_gram23_run0 := by decide +kernel

private theorem box27919_6_gram23_run : box27919_6_gram1_right.bind (run row27919Orientation.signs 3 0x321021733271) = box27919_6_gram23_run0 :=
  box27919_6_gram23_run0_eq

def box27919_6_gram23 : Tree 12 := .close 3 0x321021733271
private theorem box27919_6_gram23_checked : box27919_6_gram23.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box27919_6_gram23_run (by decide +kernel)

def box27919_6_gram1 : Tree 12 := .split 7 0x321021b5b175b28771b5b7818271 3 7 (81550258884179) box27919_6_gram2 box27919_6_gram23
theorem box27919_6_gram1_checked : box27919_6_gram1.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27919_6_gram1_run box27919_6_gram1_left_eq box27919_6_gram1_right_eq box27919_6_gram2_checked box27919_6_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
