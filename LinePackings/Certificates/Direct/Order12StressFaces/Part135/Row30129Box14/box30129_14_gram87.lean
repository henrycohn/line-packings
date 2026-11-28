module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box14.Bounds

/-! # Gram checks for row 30129 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram86_left.bind (run row30129Orientation.signs 7 0x42b8b2a5a28585ba86b5ba85b485))).map Grid.toRows)
private def box30129_14_gram87_run0 : Option (Grid 12) := box30129_14_gram87_run0Rows.map Grid.ofRows
private theorem box30129_14_gram87_run0_eq : (box30129_14_gram86_left.bind (run row30129Orientation.signs 7 0x42b8b2a5a28585ba86b5ba85b485)) = box30129_14_gram87_run0 := by decide +kernel

private theorem box30129_14_gram87_run : box30129_14_gram86_left.bind (run row30129Orientation.signs 7 0x42b8b2a5a28585ba86b5ba85b485) = box30129_14_gram87_run0 :=
  box30129_14_gram87_run0_eq

private def box30129_14_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram87_run0 0 0 4 5 (74983650737726) false).map Grid.toRows)
private def box30129_14_gram87_left : Option (Grid 12) := box30129_14_gram87_leftRows.map Grid.ofRows
private theorem box30129_14_gram87_left_eq : splitChild? row30129Orientation.signs box30129_14_gram87_run0 0 0 4 5 (74983650737726) false = box30129_14_gram87_left := by decide +kernel

private def box30129_14_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram87_run0 0 0 4 5 (74983650737726) true).map Grid.toRows)
private def box30129_14_gram87_right : Option (Grid 12) := box30129_14_gram87_rightRows.map Grid.ofRows
private theorem box30129_14_gram87_right_eq : splitChild? row30129Orientation.signs box30129_14_gram87_run0 0 0 4 5 (74983650737726) true = box30129_14_gram87_right := by decide +kernel

private def box30129_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram87_left.bind (run row30129Orientation.signs 7 0xb485219454919154549142959154))).map Grid.toRows)
private def box30129_14_gram88_run0 : Option (Grid 12) := box30129_14_gram88_run0Rows.map Grid.ofRows
private theorem box30129_14_gram88_run0_eq : (box30129_14_gram87_left.bind (run row30129Orientation.signs 7 0xb485219454919154549142959154)) = box30129_14_gram88_run0 := by decide +kernel

private theorem box30129_14_gram88_run : box30129_14_gram87_left.bind (run row30129Orientation.signs 7 0xb485219454919154549142959154) = box30129_14_gram88_run0 :=
  box30129_14_gram88_run0_eq

private def box30129_14_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram88_run0 0 0 2 8 (-107175707698617) false).map Grid.toRows)
private def box30129_14_gram88_left : Option (Grid 12) := box30129_14_gram88_leftRows.map Grid.ofRows
private theorem box30129_14_gram88_left_eq : splitChild? row30129Orientation.signs box30129_14_gram88_run0 0 0 2 8 (-107175707698617) false = box30129_14_gram88_left := by decide +kernel

private def box30129_14_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram88_run0 0 0 2 8 (-107175707698617) true).map Grid.toRows)
private def box30129_14_gram88_right : Option (Grid 12) := box30129_14_gram88_rightRows.map Grid.ofRows
private theorem box30129_14_gram88_right_eq : splitChild? row30129Orientation.signs box30129_14_gram88_run0 0 0 2 8 (-107175707698617) true = box30129_14_gram88_right := by decide +kernel

private def box30129_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram88_left.bind (run row30129Orientation.signs 8 0x549191545491b2549154549142b89154))).map Grid.toRows)
private def box30129_14_gram89_run0 : Option (Grid 12) := box30129_14_gram89_run0Rows.map Grid.ofRows
private theorem box30129_14_gram89_run0_eq : (box30129_14_gram88_left.bind (run row30129Orientation.signs 8 0x549191545491b2549154549142b89154)) = box30129_14_gram89_run0 := by decide +kernel

private theorem box30129_14_gram89_run : box30129_14_gram88_left.bind (run row30129Orientation.signs 8 0x549191545491b2549154549142b89154) = box30129_14_gram89_run0 :=
  box30129_14_gram89_run0_eq

private def box30129_14_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram89_run0 0 0 5 8 (-112293668944570) false).map Grid.toRows)
private def box30129_14_gram89_left : Option (Grid 12) := box30129_14_gram89_leftRows.map Grid.ofRows
private theorem box30129_14_gram89_left_eq : splitChild? row30129Orientation.signs box30129_14_gram89_run0 0 0 5 8 (-112293668944570) false = box30129_14_gram89_left := by decide +kernel

private def box30129_14_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram89_run0 0 0 5 8 (-112293668944570) true).map Grid.toRows)
private def box30129_14_gram89_right : Option (Grid 12) := box30129_14_gram89_rightRows.map Grid.ofRows
private theorem box30129_14_gram89_right_eq : splitChild? row30129Orientation.signs box30129_14_gram89_run0 0 0 5 8 (-112293668944570) true = box30129_14_gram89_right := by decide +kernel

private def box30129_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram89_left.bind (run row30129Orientation.signs 32 0x60737642645170416021612064b561b560b572a5719575942154b054b0624062615260524052654250424051502171b942b864b5a2b5b7a5b2a5a285b194b2842154654285ba64b842b8b5a886b5b2a5ba85b485a285b185))).map Grid.toRows)
private def box30129_14_gram90_run0 : Option (Grid 12) := box30129_14_gram90_run0Rows.map Grid.ofRows
private theorem box30129_14_gram90_run0_eq : (box30129_14_gram89_left.bind (run row30129Orientation.signs 32 0x60737642645170416021612064b561b560b572a5719575942154b054b0624062615260524052654250424051502171b942b864b5a2b5b7a5b2a5a285b194b2842154654285ba64b842b8b5a886b5b2a5ba85b485a285b185)) = box30129_14_gram90_run0 := by decide +kernel

private def box30129_14_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram90_run0.bind (run row30129Orientation.signs 12 0x60737642645170416021612064b561b560b572a571957594))).map Grid.toRows)
private def box30129_14_gram90_run32 : Option (Grid 12) := box30129_14_gram90_run32Rows.map Grid.ofRows
private theorem box30129_14_gram90_run32_eq : (box30129_14_gram90_run0.bind (run row30129Orientation.signs 12 0x60737642645170416021612064b561b560b572a571957594)) = box30129_14_gram90_run32 := by decide +kernel

private theorem box30129_14_gram90_run : box30129_14_gram89_left.bind (run row30129Orientation.signs 44 0x60737642645170416021612064b561b560b572a5719575942154b054b0624062615260524052654250424051502171b942b864b5a2b5b7a5b2a5a285b194b2842154654285ba64b842b8b5a886b5b2a5ba85b485a285b185) = box30129_14_gram90_run32 :=
  run_from_eq row30129Orientation.signs 32 12 0x60737642645170416021612064b561b560b572a5719575942154b054b0624062615260524052654250424051502171b942b864b5a2b5b7a5b2a5a285b194b2842154654285ba64b842b8b5a886b5b2a5ba85b485a285b185 box30129_14_gram90_run0_eq (box30129_14_gram90_run32_eq)

def box30129_14_gram90 : Tree 12 := .close 44 0x60737642645170416021612064b561b560b572a5719575942154b054b0624062615260524052654250424051502171b942b864b5a2b5b7a5b2a5a285b194b2842154654285ba64b842b8b5a886b5b2a5ba85b485a285b185
private theorem box30129_14_gram90_checked : box30129_14_gram90.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram89_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram90_run (by decide +kernel)

private def box30129_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram89_right.bind (run row30129Orientation.signs 5 0x52848254854242858254))).map Grid.toRows)
private def box30129_14_gram91_run0 : Option (Grid 12) := box30129_14_gram91_run0Rows.map Grid.ofRows
private theorem box30129_14_gram91_run0_eq : (box30129_14_gram89_right.bind (run row30129Orientation.signs 5 0x52848254854242858254)) = box30129_14_gram91_run0 := by decide +kernel

private theorem box30129_14_gram91_run : box30129_14_gram89_right.bind (run row30129Orientation.signs 5 0x52848254854242858254) = box30129_14_gram91_run0 :=
  box30129_14_gram91_run0_eq

def box30129_14_gram91 : Tree 12 := .close 5 0x52848254854242858254
private theorem box30129_14_gram91_checked : box30129_14_gram91.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram89_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram91_run (by decide +kernel)

def box30129_14_gram89 : Tree 12 := .split 8 0x549191545491b2549154549142b89154 5 8 (-112293668944570) box30129_14_gram90 box30129_14_gram91
private theorem box30129_14_gram89_checked : box30129_14_gram89.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram88_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram89_run box30129_14_gram89_left_eq box30129_14_gram89_right_eq box30129_14_gram90_checked box30129_14_gram91_checked

private def box30129_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram88_right.bind (run row30129Orientation.signs 9 0xa482a45242b8a2b582b5b2a5a285b284b254))).map Grid.toRows)
private def box30129_14_gram92_run0 : Option (Grid 12) := box30129_14_gram92_run0Rows.map Grid.ofRows
private theorem box30129_14_gram92_run0_eq : (box30129_14_gram88_right.bind (run row30129Orientation.signs 9 0xa482a45242b8a2b582b5b2a5a285b284b254)) = box30129_14_gram92_run0 := by decide +kernel

private theorem box30129_14_gram92_run : box30129_14_gram88_right.bind (run row30129Orientation.signs 9 0xa482a45242b8a2b582b5b2a5a285b284b254) = box30129_14_gram92_run0 :=
  box30129_14_gram92_run0_eq

def box30129_14_gram92 : Tree 12 := .close 9 0xa482a45242b8a2b582b5b2a5a285b284b254
private theorem box30129_14_gram92_checked : box30129_14_gram92.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram88_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram92_run (by decide +kernel)

def box30129_14_gram88 : Tree 12 := .split 7 0xb485219454919154549142959154 2 8 (-107175707698617) box30129_14_gram89 box30129_14_gram92
private theorem box30129_14_gram88_checked : box30129_14_gram88.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram87_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram88_run box30129_14_gram88_left_eq box30129_14_gram88_right_eq box30129_14_gram89_checked box30129_14_gram92_checked

private def box30129_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram87_right.bind (run row30129Orientation.signs 7 0x4251b19421944251b48521949154))).map Grid.toRows)
private def box30129_14_gram93_run0 : Option (Grid 12) := box30129_14_gram93_run0Rows.map Grid.ofRows
private theorem box30129_14_gram93_run0_eq : (box30129_14_gram87_right.bind (run row30129Orientation.signs 7 0x4251b19421944251b48521949154)) = box30129_14_gram93_run0 := by decide +kernel

private theorem box30129_14_gram93_run : box30129_14_gram87_right.bind (run row30129Orientation.signs 7 0x4251b19421944251b48521949154) = box30129_14_gram93_run0 :=
  box30129_14_gram93_run0_eq

private def box30129_14_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram93_run0 0 0 2 8 (-107175707698617) false).map Grid.toRows)
private def box30129_14_gram93_left : Option (Grid 12) := box30129_14_gram93_leftRows.map Grid.ofRows
private theorem box30129_14_gram93_left_eq : splitChild? row30129Orientation.signs box30129_14_gram93_run0 0 0 2 8 (-107175707698617) false = box30129_14_gram93_left := by decide +kernel

private def box30129_14_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram93_run0 0 0 2 8 (-107175707698617) true).map Grid.toRows)
private def box30129_14_gram93_right : Option (Grid 12) := box30129_14_gram93_rightRows.map Grid.ofRows
private theorem box30129_14_gram93_right_eq : splitChild? row30129Orientation.signs box30129_14_gram93_run0 0 0 2 8 (-107175707698617) true = box30129_14_gram93_right := by decide +kernel

private def box30129_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram93_left.bind (run row30129Orientation.signs 4 0x6152b294219442b8))).map Grid.toRows)
private def box30129_14_gram94_run0 : Option (Grid 12) := box30129_14_gram94_run0Rows.map Grid.ofRows
private theorem box30129_14_gram94_run0_eq : (box30129_14_gram93_left.bind (run row30129Orientation.signs 4 0x6152b294219442b8)) = box30129_14_gram94_run0 := by decide +kernel

private theorem box30129_14_gram94_run : box30129_14_gram93_left.bind (run row30129Orientation.signs 4 0x6152b294219442b8) = box30129_14_gram94_run0 :=
  box30129_14_gram94_run0_eq

private def box30129_14_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram94_run0 0 0 5 8 (-112293668944570) false).map Grid.toRows)
private def box30129_14_gram94_left : Option (Grid 12) := box30129_14_gram94_leftRows.map Grid.ofRows
private theorem box30129_14_gram94_left_eq : splitChild? row30129Orientation.signs box30129_14_gram94_run0 0 0 5 8 (-112293668944570) false = box30129_14_gram94_left := by decide +kernel

private def box30129_14_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram94_run0 0 0 5 8 (-112293668944570) true).map Grid.toRows)
private def box30129_14_gram94_right : Option (Grid 12) := box30129_14_gram94_rightRows.map Grid.ofRows
private theorem box30129_14_gram94_right_eq : splitChild? row30129Orientation.signs box30129_14_gram94_run0 0 0 5 8 (-112293668944570) true = box30129_14_gram94_right := by decide +kernel

private def box30129_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram94_left.bind (run row30129Orientation.signs 32 0x80a7a09780979087a0b580749854705470634062905260524052764250b187a16451425171807230321054b890a764b5a1b581b57063a0b2b0628062a9526152b052805260527642654250b187a1ba816451b2514251a0213120321085ba54b842b864b5a2b5a1b561b521b5b2a592a572a57195a985a285728586b265b2b0626152a05260526542ba81b25142515021312085ba64b854b842b8759864b5a2b5a1b581b521b5b2a5ba85a28598b4b294b19486b265b2b251425185ba64b854b842b861b8b5a8b2a886b581b5b2a5ba85b485a285b185))).map Grid.toRows)
private def box30129_14_gram95_run0 : Option (Grid 12) := box30129_14_gram95_run0Rows.map Grid.ofRows
private theorem box30129_14_gram95_run0_eq : (box30129_14_gram94_left.bind (run row30129Orientation.signs 32 0x80a7a09780979087a0b580749854705470634062905260524052764250b187a16451425171807230321054b890a764b5a1b581b57063a0b2b0628062a9526152b052805260527642654250b187a1ba816451b2514251a0213120321085ba54b842b864b5a2b5a1b561b521b5b2a592a572a57195a985a285728586b265b2b0626152a05260526542ba81b25142515021312085ba64b854b842b8759864b5a2b5a1b581b521b5b2a5ba85a28598b4b294b19486b265b2b251425185ba64b854b842b861b8b5a8b2a886b581b5b2a5ba85b485a285b185)) = box30129_14_gram95_run0 := by decide +kernel

private def box30129_14_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram95_run0.bind (run row30129Orientation.signs 32 0x80a7a09780979087a0b580749854705470634062905260524052764250b187a16451425171807230321054b890a764b5a1b581b57063a0b2b0628062a9526152b052805260527642654250b187a1ba816451b2514251a0213120321085ba54b842b864b5a2b5a1b561b521b5b2a592a572a57195a985a285728586b265b2b0626152a05260526542ba81b25142515021312085ba64b8))).map Grid.toRows)
private def box30129_14_gram95_run32 : Option (Grid 12) := box30129_14_gram95_run32Rows.map Grid.ofRows
private theorem box30129_14_gram95_run32_eq : (box30129_14_gram95_run0.bind (run row30129Orientation.signs 32 0x80a7a09780979087a0b580749854705470634062905260524052764250b187a16451425171807230321054b890a764b5a1b581b57063a0b2b0628062a9526152b052805260527642654250b187a1ba816451b2514251a0213120321085ba54b842b864b5a2b5a1b561b521b5b2a592a572a57195a985a285728586b265b2b0626152a05260526542ba81b25142515021312085ba64b8)) = box30129_14_gram95_run32 := by decide +kernel

private def box30129_14_gram95_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram95_run32.bind (run row30129Orientation.signs 32 0x80a7a09780979087a0b580749854705470634062905260524052764250b187a16451425171807230321054b890a764b5a1b581b57063a0b2b0628062a9526152b052805260527642654250b187a1ba816451b2514251))).map Grid.toRows)
private def box30129_14_gram95_run64 : Option (Grid 12) := box30129_14_gram95_run64Rows.map Grid.ofRows
private theorem box30129_14_gram95_run64_eq : (box30129_14_gram95_run32.bind (run row30129Orientation.signs 32 0x80a7a09780979087a0b580749854705470634062905260524052764250b187a16451425171807230321054b890a764b5a1b581b57063a0b2b0628062a9526152b052805260527642654250b187a1ba816451b2514251)) = box30129_14_gram95_run64 := by decide +kernel

private def box30129_14_gram95_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram95_run64.bind (run row30129Orientation.signs 11 0x80a7a09780979087a0b5807498547054706340629052))).map Grid.toRows)
private def box30129_14_gram95_run96 : Option (Grid 12) := box30129_14_gram95_run96Rows.map Grid.ofRows
private theorem box30129_14_gram95_run96_eq : (box30129_14_gram95_run64.bind (run row30129Orientation.signs 11 0x80a7a09780979087a0b5807498547054706340629052)) = box30129_14_gram95_run96 := by decide +kernel

private theorem box30129_14_gram95_run : box30129_14_gram94_left.bind (run row30129Orientation.signs 107 0x80a7a09780979087a0b580749854705470634062905260524052764250b187a16451425171807230321054b890a764b5a1b581b57063a0b2b0628062a9526152b052805260527642654250b187a1ba816451b2514251a0213120321085ba54b842b864b5a2b5a1b561b521b5b2a592a572a57195a985a285728586b265b2b0626152a05260526542ba81b25142515021312085ba64b854b842b8759864b5a2b5a1b581b521b5b2a5ba85a28598b4b294b19486b265b2b251425185ba64b854b842b861b8b5a8b2a886b581b5b2a5ba85b485a285b185) = box30129_14_gram95_run96 :=
  run_from_eq row30129Orientation.signs 32 75 0x80a7a09780979087a0b580749854705470634062905260524052764250b187a16451425171807230321054b890a764b5a1b581b57063a0b2b0628062a9526152b052805260527642654250b187a1ba816451b2514251a0213120321085ba54b842b864b5a2b5a1b561b521b5b2a592a572a57195a985a285728586b265b2b0626152a05260526542ba81b25142515021312085ba64b854b842b8759864b5a2b5a1b581b521b5b2a5ba85a28598b4b294b19486b265b2b251425185ba64b854b842b861b8b5a8b2a886b581b5b2a5ba85b485a285b185 box30129_14_gram95_run0_eq (run_from_eq row30129Orientation.signs 32 43 0x80a7a09780979087a0b580749854705470634062905260524052764250b187a16451425171807230321054b890a764b5a1b581b57063a0b2b0628062a9526152b052805260527642654250b187a1ba816451b2514251a0213120321085ba54b842b864b5a2b5a1b561b521b5b2a592a572a57195a985a285728586b265b2b0626152a05260526542ba81b25142515021312085ba64b8 box30129_14_gram95_run32_eq (run_from_eq row30129Orientation.signs 32 11 0x80a7a09780979087a0b580749854705470634062905260524052764250b187a16451425171807230321054b890a764b5a1b581b57063a0b2b0628062a9526152b052805260527642654250b187a1ba816451b2514251 box30129_14_gram95_run64_eq (box30129_14_gram95_run96_eq)))

def box30129_14_gram95 : Tree 12 := .close 107 0x80a7a09780979087a0b580749854705470634062905260524052764250b187a16451425171807230321054b890a764b5a1b581b57063a0b2b0628062a9526152b052805260527642654250b187a1ba816451b2514251a0213120321085ba54b842b864b5a2b5a1b561b521b5b2a592a572a57195a985a285728586b265b2b0626152a05260526542ba81b25142515021312085ba64b854b842b8759864b5a2b5a1b581b521b5b2a5ba85a28598b4b294b19486b265b2b251425185ba64b854b842b861b8b5a8b2a886b581b5b2a5ba85b485a285b185
private theorem box30129_14_gram95_checked : box30129_14_gram95.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram94_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram95_run (by decide +kernel)

private def box30129_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram94_right.bind (run row30129Orientation.signs 5 0x312042b8b2a5a285b185))).map Grid.toRows)
private def box30129_14_gram96_run0 : Option (Grid 12) := box30129_14_gram96_run0Rows.map Grid.ofRows
private theorem box30129_14_gram96_run0_eq : (box30129_14_gram94_right.bind (run row30129Orientation.signs 5 0x312042b8b2a5a285b185)) = box30129_14_gram96_run0 := by decide +kernel

private theorem box30129_14_gram96_run : box30129_14_gram94_right.bind (run row30129Orientation.signs 5 0x312042b8b2a5a285b185) = box30129_14_gram96_run0 :=
  box30129_14_gram96_run0_eq

private def box30129_14_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram96_run0 0 0 4 5 (96116716691252) false).map Grid.toRows)
private def box30129_14_gram96_left : Option (Grid 12) := box30129_14_gram96_leftRows.map Grid.ofRows
private theorem box30129_14_gram96_left_eq : splitChild? row30129Orientation.signs box30129_14_gram96_run0 0 0 4 5 (96116716691252) false = box30129_14_gram96_left := by decide +kernel

private def box30129_14_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram96_run0 0 0 4 5 (96116716691252) true).map Grid.toRows)
private def box30129_14_gram96_right : Option (Grid 12) := box30129_14_gram96_rightRows.map Grid.ofRows
private theorem box30129_14_gram96_right_eq : splitChild? row30129Orientation.signs box30129_14_gram96_run0 0 0 4 5 (96116716691252) true = box30129_14_gram96_right := by decide +kernel

private def box30129_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram96_left.bind (run row30129Orientation.signs 4 0x75949154a4524251))).map Grid.toRows)
private def box30129_14_gram97_run0 : Option (Grid 12) := box30129_14_gram97_run0Rows.map Grid.ofRows
private theorem box30129_14_gram97_run0_eq : (box30129_14_gram96_left.bind (run row30129Orientation.signs 4 0x75949154a4524251)) = box30129_14_gram97_run0 := by decide +kernel

private theorem box30129_14_gram97_run : box30129_14_gram96_left.bind (run row30129Orientation.signs 4 0x75949154a4524251) = box30129_14_gram97_run0 :=
  box30129_14_gram97_run0_eq

private def box30129_14_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram97_run0 0 0 2 8 (-124201326705932) false).map Grid.toRows)
private def box30129_14_gram97_left : Option (Grid 12) := box30129_14_gram97_leftRows.map Grid.ofRows
private theorem box30129_14_gram97_left_eq : splitChild? row30129Orientation.signs box30129_14_gram97_run0 0 0 2 8 (-124201326705932) false = box30129_14_gram97_left := by decide +kernel

private def box30129_14_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram97_run0 0 0 2 8 (-124201326705932) true).map Grid.toRows)
private def box30129_14_gram97_right : Option (Grid 12) := box30129_14_gram97_rightRows.map Grid.ofRows
private theorem box30129_14_gram97_right_eq : splitChild? row30129Orientation.signs box30129_14_gram97_run0 0 0 2 8 (-124201326705932) true = box30129_14_gram97_right := by decide +kernel

private def box30129_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram97_left.bind (run row30129Orientation.signs 10 0x321031203210612031203210b294215442b86582))).map Grid.toRows)
private def box30129_14_gram98_run0 : Option (Grid 12) := box30129_14_gram98_run0Rows.map Grid.ofRows
private theorem box30129_14_gram98_run0_eq : (box30129_14_gram97_left.bind (run row30129Orientation.signs 10 0x321031203210612031203210b294215442b86582)) = box30129_14_gram98_run0 := by decide +kernel

private theorem box30129_14_gram98_run : box30129_14_gram97_left.bind (run row30129Orientation.signs 10 0x321031203210612031203210b294215442b86582) = box30129_14_gram98_run0 :=
  box30129_14_gram98_run0_eq

private def box30129_14_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram98_run0 0 0 5 8 (-99718656973712) false).map Grid.toRows)
private def box30129_14_gram98_left : Option (Grid 12) := box30129_14_gram98_leftRows.map Grid.ofRows
private theorem box30129_14_gram98_left_eq : splitChild? row30129Orientation.signs box30129_14_gram98_run0 0 0 5 8 (-99718656973712) false = box30129_14_gram98_left := by decide +kernel

private def box30129_14_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram98_run0 0 0 5 8 (-99718656973712) true).map Grid.toRows)
private def box30129_14_gram98_right : Option (Grid 12) := box30129_14_gram98_rightRows.map Grid.ofRows
private theorem box30129_14_gram98_right_eq : splitChild? row30129Orientation.signs box30129_14_gram98_run0 0 0 5 8 (-99718656973712) true = box30129_14_gram98_right := by decide +kernel

private def box30129_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram98_left.bind (run row30129Orientation.signs 32 0x607376426042407170417120721064b572a571957063406260524052764275425041726465824062605276426451504142b886b564b5b265b28465824062615260526542645142b886b564b5b26572a465826152502161ba64b8a6b586b5a4b5ba852154a45242b8b5a8b2a572a5b485a285b185))).map Grid.toRows)
private def box30129_14_gram99_run0 : Option (Grid 12) := box30129_14_gram99_run0Rows.map Grid.ofRows
private theorem box30129_14_gram99_run0_eq : (box30129_14_gram98_left.bind (run row30129Orientation.signs 32 0x607376426042407170417120721064b572a571957063406260524052764275425041726465824062605276426451504142b886b564b5b265b28465824062615260526542645142b886b564b5b26572a465826152502161ba64b8a6b586b5a4b5ba852154a45242b8b5a8b2a572a5b485a285b185)) = box30129_14_gram99_run0 := by decide +kernel

private def box30129_14_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram99_run0.bind (run row30129Orientation.signs 26 0x607376426042407170417120721064b572a571957063406260524052764275425041726465824062605276426451504142b886b5))).map Grid.toRows)
private def box30129_14_gram99_run32 : Option (Grid 12) := box30129_14_gram99_run32Rows.map Grid.ofRows
private theorem box30129_14_gram99_run32_eq : (box30129_14_gram99_run0.bind (run row30129Orientation.signs 26 0x607376426042407170417120721064b572a571957063406260524052764275425041726465824062605276426451504142b886b5)) = box30129_14_gram99_run32 := by decide +kernel

private theorem box30129_14_gram99_run : box30129_14_gram98_left.bind (run row30129Orientation.signs 58 0x607376426042407170417120721064b572a571957063406260524052764275425041726465824062605276426451504142b886b564b5b265b28465824062615260526542645142b886b564b5b26572a465826152502161ba64b8a6b586b5a4b5ba852154a45242b8b5a8b2a572a5b485a285b185) = box30129_14_gram99_run32 :=
  run_from_eq row30129Orientation.signs 32 26 0x607376426042407170417120721064b572a571957063406260524052764275425041726465824062605276426451504142b886b564b5b265b28465824062615260526542645142b886b564b5b26572a465826152502161ba64b8a6b586b5a4b5ba852154a45242b8b5a8b2a572a5b485a285b185 box30129_14_gram99_run0_eq (box30129_14_gram99_run32_eq)

def box30129_14_gram99 : Tree 12 := .close 58 0x607376426042407170417120721064b572a571957063406260524052764275425041726465824062605276426451504142b886b564b5b265b28465824062615260526542645142b886b564b5b26572a465826152502161ba64b8a6b586b5a4b5ba852154a45242b8b5a8b2a572a5b485a285b185
private theorem box30129_14_gram99_checked : box30129_14_gram99.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram98_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram99_run (by decide +kernel)

private def box30129_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram98_right.bind (run row30129Orientation.signs 32 0x2170721072a5719521949254706376426451754171206120721064b572a57195706360527642754264515041723042b87063658240626152605276426451504186b564b561b5b185b26572a4b2946582a4824062a45281526052502142b886b564b56485b2652154658261ba42b886b5b2656582a652615264b886b572a5ba85a2856582))).map Grid.toRows)
private def box30129_14_gram100_run0 : Option (Grid 12) := box30129_14_gram100_run0Rows.map Grid.ofRows
private theorem box30129_14_gram100_run0_eq : (box30129_14_gram98_right.bind (run row30129Orientation.signs 32 0x2170721072a5719521949254706376426451754171206120721064b572a57195706360527642754264515041723042b87063658240626152605276426451504186b564b561b5b185b26572a4b2946582a4824062a45281526052502142b886b564b56485b2652154658261ba42b886b5b2656582a652615264b886b572a5ba85a2856582)) = box30129_14_gram100_run0 := by decide +kernel

private def box30129_14_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram100_run0.bind (run row30129Orientation.signs 32 0x2170721072a5719521949254706376426451754171206120721064b572a57195706360527642754264515041723042b87063658240626152605276426451504186b564b5))).map Grid.toRows)
private def box30129_14_gram100_run32 : Option (Grid 12) := box30129_14_gram100_run32Rows.map Grid.ofRows
private theorem box30129_14_gram100_run32_eq : (box30129_14_gram100_run0.bind (run row30129Orientation.signs 32 0x2170721072a5719521949254706376426451754171206120721064b572a57195706360527642754264515041723042b87063658240626152605276426451504186b564b5)) = box30129_14_gram100_run32 := by decide +kernel

private def box30129_14_gram100_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram100_run32.bind (run row30129Orientation.signs 2 0x21707210))).map Grid.toRows)
private def box30129_14_gram100_run64 : Option (Grid 12) := box30129_14_gram100_run64Rows.map Grid.ofRows
private theorem box30129_14_gram100_run64_eq : (box30129_14_gram100_run32.bind (run row30129Orientation.signs 2 0x21707210)) = box30129_14_gram100_run64 := by decide +kernel

private theorem box30129_14_gram100_run : box30129_14_gram98_right.bind (run row30129Orientation.signs 66 0x2170721072a5719521949254706376426451754171206120721064b572a57195706360527642754264515041723042b87063658240626152605276426451504186b564b561b5b185b26572a4b2946582a4824062a45281526052502142b886b564b56485b2652154658261ba42b886b5b2656582a652615264b886b572a5ba85a2856582) = box30129_14_gram100_run64 :=
  run_from_eq row30129Orientation.signs 32 34 0x2170721072a5719521949254706376426451754171206120721064b572a57195706360527642754264515041723042b87063658240626152605276426451504186b564b561b5b185b26572a4b2946582a4824062a45281526052502142b886b564b56485b2652154658261ba42b886b5b2656582a652615264b886b572a5ba85a2856582 box30129_14_gram100_run0_eq (run_from_eq row30129Orientation.signs 32 2 0x2170721072a5719521949254706376426451754171206120721064b572a57195706360527642754264515041723042b87063658240626152605276426451504186b564b5 box30129_14_gram100_run32_eq (box30129_14_gram100_run64_eq))

def box30129_14_gram100 : Tree 12 := .close 66 0x2170721072a5719521949254706376426451754171206120721064b572a57195706360527642754264515041723042b87063658240626152605276426451504186b564b561b5b185b26572a4b2946582a4824062a45281526052502142b886b564b56485b2652154658261ba42b886b5b2656582a652615264b886b572a5ba85a2856582
private theorem box30129_14_gram100_checked : box30129_14_gram100.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram98_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram100_run (by decide +kernel)

def box30129_14_gram98 : Tree 12 := .split 10 0x321031203210612031203210b294215442b86582 5 8 (-99718656973712) box30129_14_gram99 box30129_14_gram100
private theorem box30129_14_gram98_checked : box30129_14_gram98.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram97_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram98_run box30129_14_gram98_left_eq box30129_14_gram98_right_eq box30129_14_gram99_checked box30129_14_gram100_checked

private def box30129_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram97_right.bind (run row30129Orientation.signs 32 0x6042407174517120721042b864b572a57195b2652194b28475647654925470636582b482648260528642764250b16451612061ba74b942b864b5a2b560b5b7a572a5b26572a46582a482b562b0626152b05260526542502164b8a6b5a4b5a2b5ba85b194b284b754215486b2b482b56242b8b2a5a285b2846582b482))).map Grid.toRows)
private def box30129_14_gram101_run0 : Option (Grid 12) := box30129_14_gram101_run0Rows.map Grid.ofRows
private theorem box30129_14_gram101_run0_eq : (box30129_14_gram97_right.bind (run row30129Orientation.signs 32 0x6042407174517120721042b864b572a57195b2652194b28475647654925470636582b482648260528642764250b16451612061ba74b942b864b5a2b560b5b7a572a5b26572a46582a482b562b0626152b05260526542502164b8a6b5a4b5a2b5ba85b194b284b754215486b2b482b56242b8b2a5a285b2846582b482)) = box30129_14_gram101_run0 := by decide +kernel

private def box30129_14_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram101_run0.bind (run row30129Orientation.signs 30 0x6042407174517120721042b864b572a57195b2652194b28475647654925470636582b482648260528642764250b16451612061ba74b942b864b5a2b5))).map Grid.toRows)
private def box30129_14_gram101_run32 : Option (Grid 12) := box30129_14_gram101_run32Rows.map Grid.ofRows
private theorem box30129_14_gram101_run32_eq : (box30129_14_gram101_run0.bind (run row30129Orientation.signs 30 0x6042407174517120721042b864b572a57195b2652194b28475647654925470636582b482648260528642764250b16451612061ba74b942b864b5a2b5)) = box30129_14_gram101_run32 := by decide +kernel

private theorem box30129_14_gram101_run : box30129_14_gram97_right.bind (run row30129Orientation.signs 62 0x6042407174517120721042b864b572a57195b2652194b28475647654925470636582b482648260528642764250b16451612061ba74b942b864b5a2b560b5b7a572a5b26572a46582a482b562b0626152b05260526542502164b8a6b5a4b5a2b5ba85b194b284b754215486b2b482b56242b8b2a5a285b2846582b482) = box30129_14_gram101_run32 :=
  run_from_eq row30129Orientation.signs 32 30 0x6042407174517120721042b864b572a57195b2652194b28475647654925470636582b482648260528642764250b16451612061ba74b942b864b5a2b560b5b7a572a5b26572a46582a482b562b0626152b05260526542502164b8a6b5a4b5a2b5ba85b194b284b754215486b2b482b56242b8b2a5a285b2846582b482 box30129_14_gram101_run0_eq (box30129_14_gram101_run32_eq)

def box30129_14_gram101 : Tree 12 := .close 62 0x6042407174517120721042b864b572a57195b2652194b28475647654925470636582b482648260528642764250b16451612061ba74b942b864b5a2b560b5b7a572a5b26572a46582a482b562b0626152b05260526542502164b8a6b5a4b5a2b5ba85b194b284b754215486b2b482b56242b8b2a5a285b2846582b482
private theorem box30129_14_gram101_checked : box30129_14_gram101.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram97_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram101_run (by decide +kernel)

def box30129_14_gram97 : Tree 12 := .split 4 0x75949154a4524251 2 8 (-124201326705932) box30129_14_gram98 box30129_14_gram101
private theorem box30129_14_gram97_checked : box30129_14_gram97.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram96_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram97_run box30129_14_gram97_left_eq box30129_14_gram97_right_eq box30129_14_gram98_checked box30129_14_gram101_checked

private def box30129_14_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram96_right.bind (run row30129Orientation.signs 13 0xb28460323210b294b194502131203210b48575a4219491544251))).map Grid.toRows)
private def box30129_14_gram102_run0 : Option (Grid 12) := box30129_14_gram102_run0Rows.map Grid.ofRows
private theorem box30129_14_gram102_run0_eq : (box30129_14_gram96_right.bind (run row30129Orientation.signs 13 0xb28460323210b294b194502131203210b48575a4219491544251)) = box30129_14_gram102_run0 := by decide +kernel

private theorem box30129_14_gram102_run : box30129_14_gram96_right.bind (run row30129Orientation.signs 13 0xb28460323210b294b194502131203210b48575a4219491544251) = box30129_14_gram102_run0 :=
  box30129_14_gram102_run0_eq

private def box30129_14_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram102_run0 0 0 2 8 (-124201326705932) false).map Grid.toRows)
private def box30129_14_gram102_left : Option (Grid 12) := box30129_14_gram102_leftRows.map Grid.ofRows
private theorem box30129_14_gram102_left_eq : splitChild? row30129Orientation.signs box30129_14_gram102_run0 0 0 2 8 (-124201326705932) false = box30129_14_gram102_left := by decide +kernel

private def box30129_14_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram102_run0 0 0 2 8 (-124201326705932) true).map Grid.toRows)
private def box30129_14_gram102_right : Option (Grid 12) := box30129_14_gram102_rightRows.map Grid.ofRows
private theorem box30129_14_gram102_right_eq : splitChild? row30129Orientation.signs box30129_14_gram102_run0 0 0 2 8 (-124201326705932) true = box30129_14_gram102_right := by decide +kernel

private def box30129_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram102_left.bind (run row30129Orientation.signs 32 0x547074507540705470634062405276426042504250b16451612042b864b560b5b265b16572a46154b0546582b0624062a45261526052405250b1645161ba42b8a6b564b5ba85b265b05486b2a6826582b062b05261425042603250b140515021321064b8b2652194b28486b26582b062b052504242b872a5a285b265b28486b26582))).map Grid.toRows)
private def box30129_14_gram103_run0 : Option (Grid 12) := box30129_14_gram103_run0Rows.map Grid.ofRows
private theorem box30129_14_gram103_run0_eq : (box30129_14_gram102_left.bind (run row30129Orientation.signs 32 0x547074507540705470634062405276426042504250b16451612042b864b560b5b265b16572a46154b0546582b0624062a45261526052405250b1645161ba42b8a6b564b5ba85b265b05486b2a6826582b062b05261425042603250b140515021321064b8b2652194b28486b26582b062b052504242b872a5a285b265b28486b26582)) = box30129_14_gram103_run0 := by decide +kernel

private def box30129_14_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram103_run0.bind (run row30129Orientation.signs 32 0x547074507540705470634062405276426042504250b16451612042b864b560b5b265b16572a46154b0546582b0624062a45261526052405250b1645161ba42b8a6b5))).map Grid.toRows)
private def box30129_14_gram103_run32 : Option (Grid 12) := box30129_14_gram103_run32Rows.map Grid.ofRows
private theorem box30129_14_gram103_run32_eq : (box30129_14_gram103_run0.bind (run row30129Orientation.signs 32 0x547074507540705470634062405276426042504250b16451612042b864b560b5b265b16572a46154b0546582b0624062a45261526052405250b1645161ba42b8a6b5)) = box30129_14_gram103_run32 := by decide +kernel

private def box30129_14_gram103_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram103_run32.bind (run row30129Orientation.signs 1 0x5470))).map Grid.toRows)
private def box30129_14_gram103_run64 : Option (Grid 12) := box30129_14_gram103_run64Rows.map Grid.ofRows
private theorem box30129_14_gram103_run64_eq : (box30129_14_gram103_run32.bind (run row30129Orientation.signs 1 0x5470)) = box30129_14_gram103_run64 := by decide +kernel

private theorem box30129_14_gram103_run : box30129_14_gram102_left.bind (run row30129Orientation.signs 65 0x547074507540705470634062405276426042504250b16451612042b864b560b5b265b16572a46154b0546582b0624062a45261526052405250b1645161ba42b8a6b564b5ba85b265b05486b2a6826582b062b05261425042603250b140515021321064b8b2652194b28486b26582b062b052504242b872a5a285b265b28486b26582) = box30129_14_gram103_run64 :=
  run_from_eq row30129Orientation.signs 32 33 0x547074507540705470634062405276426042504250b16451612042b864b560b5b265b16572a46154b0546582b0624062a45261526052405250b1645161ba42b8a6b564b5ba85b265b05486b2a6826582b062b05261425042603250b140515021321064b8b2652194b28486b26582b062b052504242b872a5a285b265b28486b26582 box30129_14_gram103_run0_eq (run_from_eq row30129Orientation.signs 32 1 0x547074507540705470634062405276426042504250b16451612042b864b560b5b265b16572a46154b0546582b0624062a45261526052405250b1645161ba42b8a6b5 box30129_14_gram103_run32_eq (box30129_14_gram103_run64_eq))

def box30129_14_gram103 : Tree 12 := .close 65 0x547074507540705470634062405276426042504250b16451612042b864b560b5b265b16572a46154b0546582b0624062a45261526052405250b1645161ba42b8a6b564b5ba85b265b05486b2a6826582b062b05261425042603250b140515021321064b8b2652194b28486b26582b062b052504242b872a5a285b265b28486b26582
private theorem box30129_14_gram103_checked : box30129_14_gram103.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram102_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram103_run (by decide +kernel)

private def box30129_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram102_right.bind (run row30129Orientation.signs 25 0x612061b560b550b26582b562b0626152b0526052654250b164b8b1942194b28486b2b482b562b062b05242b8b2a5a285b284))).map Grid.toRows)
private def box30129_14_gram104_run0 : Option (Grid 12) := box30129_14_gram104_run0Rows.map Grid.ofRows
private theorem box30129_14_gram104_run0_eq : (box30129_14_gram102_right.bind (run row30129Orientation.signs 25 0x612061b560b550b26582b562b0626152b0526052654250b164b8b1942194b28486b2b482b562b062b05242b8b2a5a285b284)) = box30129_14_gram104_run0 := by decide +kernel

private theorem box30129_14_gram104_run : box30129_14_gram102_right.bind (run row30129Orientation.signs 25 0x612061b560b550b26582b562b0626152b0526052654250b164b8b1942194b28486b2b482b562b062b05242b8b2a5a285b284) = box30129_14_gram104_run0 :=
  box30129_14_gram104_run0_eq

def box30129_14_gram104 : Tree 12 := .close 25 0x612061b560b550b26582b562b0626152b0526052654250b164b8b1942194b28486b2b482b562b062b05242b8b2a5a285b284
private theorem box30129_14_gram104_checked : box30129_14_gram104.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram102_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram104_run (by decide +kernel)

def box30129_14_gram102 : Tree 12 := .split 13 0xb28460323210b294b194502131203210b48575a4219491544251 2 8 (-124201326705932) box30129_14_gram103 box30129_14_gram104
private theorem box30129_14_gram102_checked : box30129_14_gram102.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram96_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram102_run box30129_14_gram102_left_eq box30129_14_gram102_right_eq box30129_14_gram103_checked box30129_14_gram104_checked

def box30129_14_gram96 : Tree 12 := .split 5 0x312042b8b2a5a285b185 4 5 (96116716691252) box30129_14_gram97 box30129_14_gram102
private theorem box30129_14_gram96_checked : box30129_14_gram96.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram94_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram96_run box30129_14_gram96_left_eq box30129_14_gram96_right_eq box30129_14_gram97_checked box30129_14_gram102_checked

def box30129_14_gram94 : Tree 12 := .split 4 0x6152b294219442b8 5 8 (-112293668944570) box30129_14_gram95 box30129_14_gram96
private theorem box30129_14_gram94_checked : box30129_14_gram94.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram93_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram94_run box30129_14_gram94_left_eq box30129_14_gram94_right_eq box30129_14_gram95_checked box30129_14_gram96_checked

private def box30129_14_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram93_right.bind (run row30129Orientation.signs 32 0x5241542142b882b5b2652194b284b58265828642645164b842b861b882b581b5b265b194b28486b285b2b5826582b482615261ba42b8a6b582b5b2a5ba85a285b185b28486b285b2a682b5826582614264b842b882b5b2a5a2852194b28486b2425185ba42b82194b284ba8242b8b2a5a285))).map Grid.toRows)
private def box30129_14_gram105_run0 : Option (Grid 12) := box30129_14_gram105_run0Rows.map Grid.ofRows
private theorem box30129_14_gram105_run0_eq : (box30129_14_gram93_right.bind (run row30129Orientation.signs 32 0x5241542142b882b5b2652194b284b58265828642645164b842b861b882b581b5b265b194b28486b285b2b5826582b482615261ba42b8a6b582b5b2a5ba85a285b185b28486b285b2a682b5826582614264b842b882b5b2a5a2852194b28486b2425185ba42b82194b284ba8242b8b2a5a285)) = box30129_14_gram105_run0 := by decide +kernel

private def box30129_14_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram105_run0.bind (run row30129Orientation.signs 25 0x5241542142b882b5b2652194b284b58265828642645164b842b861b882b581b5b265b194b28486b285b2b5826582b4826152))).map Grid.toRows)
private def box30129_14_gram105_run32 : Option (Grid 12) := box30129_14_gram105_run32Rows.map Grid.ofRows
private theorem box30129_14_gram105_run32_eq : (box30129_14_gram105_run0.bind (run row30129Orientation.signs 25 0x5241542142b882b5b2652194b284b58265828642645164b842b861b882b581b5b265b194b28486b285b2b5826582b4826152)) = box30129_14_gram105_run32 := by decide +kernel

private theorem box30129_14_gram105_run : box30129_14_gram93_right.bind (run row30129Orientation.signs 57 0x5241542142b882b5b2652194b284b58265828642645164b842b861b882b581b5b265b194b28486b285b2b5826582b482615261ba42b8a6b582b5b2a5ba85a285b185b28486b285b2a682b5826582614264b842b882b5b2a5a2852194b28486b2425185ba42b82194b284ba8242b8b2a5a285) = box30129_14_gram105_run32 :=
  run_from_eq row30129Orientation.signs 32 25 0x5241542142b882b5b2652194b284b58265828642645164b842b861b882b581b5b265b194b28486b285b2b5826582b482615261ba42b8a6b582b5b2a5ba85a285b185b28486b285b2a682b5826582614264b842b882b5b2a5a2852194b28486b2425185ba42b82194b284ba8242b8b2a5a285 box30129_14_gram105_run0_eq (box30129_14_gram105_run32_eq)

def box30129_14_gram105 : Tree 12 := .close 57 0x5241542142b882b5b2652194b284b58265828642645164b842b861b882b581b5b265b194b28486b285b2b5826582b482615261ba42b8a6b582b5b2a5ba85a285b185b28486b285b2a682b5826582614264b842b882b5b2a5a2852194b28486b2425185ba42b82194b284ba8242b8b2a5a285
private theorem box30129_14_gram105_checked : box30129_14_gram105.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram93_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram105_run (by decide +kernel)

def box30129_14_gram93 : Tree 12 := .split 7 0x4251b19421944251b48521949154 2 8 (-107175707698617) box30129_14_gram94 box30129_14_gram105
private theorem box30129_14_gram93_checked : box30129_14_gram93.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram87_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram93_run box30129_14_gram93_left_eq box30129_14_gram93_right_eq box30129_14_gram94_checked box30129_14_gram105_checked

def box30129_14_gram87 : Tree 12 := .split 7 0x42b8b2a5a28585ba86b5ba85b485 4 5 (74983650737726) box30129_14_gram88 box30129_14_gram93
theorem box30129_14_gram87_checked : box30129_14_gram87.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram86_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram87_run box30129_14_gram87_left_eq box30129_14_gram87_right_eq box30129_14_gram88_checked box30129_14_gram93_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
