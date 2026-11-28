module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram493_right.bind (run row27686Orientation.signs 6 0x213070323270a471a3717031))).map Grid.toRows)
private def box27686_25_gram523_run0 : Option (Grid 12) := box27686_25_gram523_run0Rows.map Grid.ofRows
private theorem box27686_25_gram523_run0_eq : (box27686_25_gram493_right.bind (run row27686Orientation.signs 6 0x213070323270a471a3717031)) = box27686_25_gram523_run0 := by decide +kernel

private theorem box27686_25_gram523_run : box27686_25_gram493_right.bind (run row27686Orientation.signs 6 0x213070323270a471a3717031) = box27686_25_gram523_run0 :=
  box27686_25_gram523_run0_eq

private def box27686_25_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram523_run0 0 0 3 7 (-51155392891709) false).map Grid.toRows)
private def box27686_25_gram523_left : Option (Grid 12) := box27686_25_gram523_leftRows.map Grid.ofRows
private theorem box27686_25_gram523_left_eq : splitChild? row27686Orientation.signs box27686_25_gram523_run0 0 0 3 7 (-51155392891709) false = box27686_25_gram523_left := by decide +kernel

private def box27686_25_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram523_run0 0 0 3 7 (-51155392891709) true).map Grid.toRows)
private def box27686_25_gram523_right : Option (Grid 12) := box27686_25_gram523_rightRows.map Grid.ofRows
private theorem box27686_25_gram523_right_eq : splitChild? row27686Orientation.signs box27686_25_gram523_run0 0 0 3 7 (-51155392891709) true = box27686_25_gram523_right := by decide +kernel

private def box27686_25_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram523_left.bind (run row27686Orientation.signs 3 0x734143a771a3))).map Grid.toRows)
private def box27686_25_gram524_run0 : Option (Grid 12) := box27686_25_gram524_run0Rows.map Grid.ofRows
private theorem box27686_25_gram524_run0_eq : (box27686_25_gram523_left.bind (run row27686Orientation.signs 3 0x734143a771a3)) = box27686_25_gram524_run0 := by decide +kernel

private theorem box27686_25_gram524_run : box27686_25_gram523_left.bind (run row27686Orientation.signs 3 0x734143a771a3) = box27686_25_gram524_run0 :=
  box27686_25_gram524_run0_eq

def box27686_25_gram524 : Tree 12 := .close 3 0x734143a771a3
private theorem box27686_25_gram524_checked : box27686_25_gram524.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram523_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram524_run (by decide +kernel)

private def box27686_25_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram523_right.bind (run row27686Orientation.signs 32 0x21737132213032104375957475a321735471a37153712130321075a3a17321737132a371537192302130321075a32173713253712130321075a3217321303210a273217321303210217397313270))).map Grid.toRows)
private def box27686_25_gram525_run0 : Option (Grid 12) := box27686_25_gram525_run0Rows.map Grid.ofRows
private theorem box27686_25_gram525_run0_eq : (box27686_25_gram523_right.bind (run row27686Orientation.signs 32 0x21737132213032104375957475a321735471a37153712130321075a3a17321737132a371537192302130321075a32173713253712130321075a3217321303210a273217321303210217397313270)) = box27686_25_gram525_run0 := by decide +kernel

private def box27686_25_gram525_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram525_run0.bind (run row27686Orientation.signs 7 0x21737132213032104375957475a3))).map Grid.toRows)
private def box27686_25_gram525_run32 : Option (Grid 12) := box27686_25_gram525_run32Rows.map Grid.ofRows
private theorem box27686_25_gram525_run32_eq : (box27686_25_gram525_run0.bind (run row27686Orientation.signs 7 0x21737132213032104375957475a3)) = box27686_25_gram525_run32 := by decide +kernel

private theorem box27686_25_gram525_run : box27686_25_gram523_right.bind (run row27686Orientation.signs 39 0x21737132213032104375957475a321735471a37153712130321075a3a17321737132a371537192302130321075a32173713253712130321075a3217321303210a273217321303210217397313270) = box27686_25_gram525_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x21737132213032104375957475a321735471a37153712130321075a3a17321737132a371537192302130321075a32173713253712130321075a3217321303210a273217321303210217397313270 box27686_25_gram525_run0_eq (box27686_25_gram525_run32_eq)

private def box27686_25_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram525_run32 0 0 1 10 (135538495237076) false).map Grid.toRows)
private def box27686_25_gram525_left : Option (Grid 12) := box27686_25_gram525_leftRows.map Grid.ofRows
private theorem box27686_25_gram525_left_eq : splitChild? row27686Orientation.signs box27686_25_gram525_run32 0 0 1 10 (135538495237076) false = box27686_25_gram525_left := by decide +kernel

private def box27686_25_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram525_run32 0 0 1 10 (135538495237076) true).map Grid.toRows)
private def box27686_25_gram525_right : Option (Grid 12) := box27686_25_gram525_rightRows.map Grid.ofRows
private theorem box27686_25_gram525_right_eq : splitChild? row27686Orientation.signs box27686_25_gram525_run32 0 0 1 10 (135538495237076) true = box27686_25_gram525_right := by decide +kernel

private def box27686_25_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram525_left.bind (run row27686Orientation.signs 1 0x6320))).map Grid.toRows)
private def box27686_25_gram526_run0 : Option (Grid 12) := box27686_25_gram526_run0Rows.map Grid.ofRows
private theorem box27686_25_gram526_run0_eq : (box27686_25_gram525_left.bind (run row27686Orientation.signs 1 0x6320)) = box27686_25_gram526_run0 := by decide +kernel

private theorem box27686_25_gram526_run : box27686_25_gram525_left.bind (run row27686Orientation.signs 1 0x6320) = box27686_25_gram526_run0 :=
  box27686_25_gram526_run0_eq

private def box27686_25_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram526_run0 0 0 1 7 (-66442648403658) false).map Grid.toRows)
private def box27686_25_gram526_left : Option (Grid 12) := box27686_25_gram526_leftRows.map Grid.ofRows
private theorem box27686_25_gram526_left_eq : splitChild? row27686Orientation.signs box27686_25_gram526_run0 0 0 1 7 (-66442648403658) false = box27686_25_gram526_left := by decide +kernel

private def box27686_25_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram526_run0 0 0 1 7 (-66442648403658) true).map Grid.toRows)
private def box27686_25_gram526_right : Option (Grid 12) := box27686_25_gram526_rightRows.map Grid.ofRows
private theorem box27686_25_gram526_right_eq : splitChild? row27686Orientation.signs box27686_25_gram526_run0 0 0 1 7 (-66442648403658) true = box27686_25_gram526_right := by decide +kernel

private def box27686_25_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram526_left.bind (run row27686Orientation.signs 32 0x21732130321052732173213032109741973150319140213032102173a073904384715371703140312130321087a38493217398539543914375a15471a37143717341))).map Grid.toRows)
private def box27686_25_gram527_run0 : Option (Grid 12) := box27686_25_gram527_run0Rows.map Grid.ofRows
private theorem box27686_25_gram527_run0_eq : (box27686_25_gram526_left.bind (run row27686Orientation.signs 32 0x21732130321052732173213032109741973150319140213032102173a073904384715371703140312130321087a38493217398539543914375a15471a37143717341)) = box27686_25_gram527_run0 := by decide +kernel

private def box27686_25_gram527_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram527_run0.bind (run row27686Orientation.signs 1 0x2173))).map Grid.toRows)
private def box27686_25_gram527_run32 : Option (Grid 12) := box27686_25_gram527_run32Rows.map Grid.ofRows
private theorem box27686_25_gram527_run32_eq : (box27686_25_gram527_run0.bind (run row27686Orientation.signs 1 0x2173)) = box27686_25_gram527_run32 := by decide +kernel

private theorem box27686_25_gram527_run : box27686_25_gram526_left.bind (run row27686Orientation.signs 33 0x21732130321052732173213032109741973150319140213032102173a073904384715371703140312130321087a38493217398539543914375a15471a37143717341) = box27686_25_gram527_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x21732130321052732173213032109741973150319140213032102173a073904384715371703140312130321087a38493217398539543914375a15471a37143717341 box27686_25_gram527_run0_eq (box27686_25_gram527_run32_eq)

private def box27686_25_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram527_run32 0 0 1 10 (126700631188467) false).map Grid.toRows)
private def box27686_25_gram527_left : Option (Grid 12) := box27686_25_gram527_leftRows.map Grid.ofRows
private theorem box27686_25_gram527_left_eq : splitChild? row27686Orientation.signs box27686_25_gram527_run32 0 0 1 10 (126700631188467) false = box27686_25_gram527_left := by decide +kernel

private def box27686_25_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram527_run32 0 0 1 10 (126700631188467) true).map Grid.toRows)
private def box27686_25_gram527_right : Option (Grid 12) := box27686_25_gram527_rightRows.map Grid.ofRows
private theorem box27686_25_gram527_right_eq : splitChild? row27686Orientation.signs box27686_25_gram527_run32 0 0 1 10 (126700631188467) true = box27686_25_gram527_right := by decide +kernel

private def box27686_25_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram527_left.bind (run row27686Orientation.signs 32 0x84939840849398408493a621984061a58493a653635296a15371a04163212130321061a5a675a97480a35273217380739853a65395436352703287a175a1a471a03121303210))).map Grid.toRows)
private def box27686_25_gram528_run0 : Option (Grid 12) := box27686_25_gram528_run0Rows.map Grid.ofRows
private theorem box27686_25_gram528_run0_eq : (box27686_25_gram527_left.bind (run row27686Orientation.signs 32 0x84939840849398408493a621984061a58493a653635296a15371a04163212130321061a5a675a97480a35273217380739853a65395436352703287a175a1a471a03121303210)) = box27686_25_gram528_run0 := by decide +kernel

private def box27686_25_gram528_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram528_run0.bind (run row27686Orientation.signs 3 0x849398408493))).map Grid.toRows)
private def box27686_25_gram528_run32 : Option (Grid 12) := box27686_25_gram528_run32Rows.map Grid.ofRows
private theorem box27686_25_gram528_run32_eq : (box27686_25_gram528_run0.bind (run row27686Orientation.signs 3 0x849398408493)) = box27686_25_gram528_run32 := by decide +kernel

private theorem box27686_25_gram528_run : box27686_25_gram527_left.bind (run row27686Orientation.signs 35 0x84939840849398408493a621984061a58493a653635296a15371a04163212130321061a5a675a97480a35273217380739853a65395436352703287a175a1a471a03121303210) = box27686_25_gram528_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x84939840849398408493a621984061a58493a653635296a15371a04163212130321061a5a675a97480a35273217380739853a65395436352703287a175a1a471a03121303210 box27686_25_gram528_run0_eq (box27686_25_gram528_run32_eq)

private def box27686_25_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram528_run32 0 0 3 7 (-36063676267790) false).map Grid.toRows)
private def box27686_25_gram528_left : Option (Grid 12) := box27686_25_gram528_leftRows.map Grid.ofRows
private theorem box27686_25_gram528_left_eq : splitChild? row27686Orientation.signs box27686_25_gram528_run32 0 0 3 7 (-36063676267790) false = box27686_25_gram528_left := by decide +kernel

private def box27686_25_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram528_run32 0 0 3 7 (-36063676267790) true).map Grid.toRows)
private def box27686_25_gram528_right : Option (Grid 12) := box27686_25_gram528_rightRows.map Grid.ofRows
private theorem box27686_25_gram528_right_eq : splitChild? row27686Orientation.signs box27686_25_gram528_run32 0 0 3 7 (-36063676267790) true = box27686_25_gram528_right := by decide +kernel

private def box27686_25_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram528_left.bind (run row27686Orientation.signs 1 0x3174))).map Grid.toRows)
private def box27686_25_gram529_run0 : Option (Grid 12) := box27686_25_gram529_run0Rows.map Grid.ofRows
private theorem box27686_25_gram529_run0_eq : (box27686_25_gram528_left.bind (run row27686Orientation.signs 1 0x3174)) = box27686_25_gram529_run0 := by decide +kernel

private theorem box27686_25_gram529_run : box27686_25_gram528_left.bind (run row27686Orientation.signs 1 0x3174) = box27686_25_gram529_run0 :=
  box27686_25_gram529_run0_eq

def box27686_25_gram529 : Tree 12 := .close 1 0x3174
private theorem box27686_25_gram529_checked : box27686_25_gram529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram528_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram529_run (by decide +kernel)

private def box27686_25_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram528_right.bind (run row27686Orientation.signs 32 0x96436492647263727691976142317621619063a996b863b8b39898b661a5a693a953607295626352763286217621a940984021309610321086b998b661a592a3a69384939673a27382735273217380736072635276327032a621862176216321a02198402130321086b961a596a3a6938493a2738273527321738073635270328471a6216321a94098402130321087a396a352732173a07380737653a3717031))).map Grid.toRows)
private def box27686_25_gram530_run0 : Option (Grid 12) := box27686_25_gram530_run0Rows.map Grid.ofRows
private theorem box27686_25_gram530_run0_eq : (box27686_25_gram528_right.bind (run row27686Orientation.signs 32 0x96436492647263727691976142317621619063a996b863b8b39898b661a5a693a953607295626352763286217621a940984021309610321086b998b661a592a3a69384939673a27382735273217380736072635276327032a621862176216321a02198402130321086b961a596a3a6938493a2738273527321738073635270328471a6216321a94098402130321087a396a352732173a07380737653a3717031)) = box27686_25_gram530_run0 := by decide +kernel

private def box27686_25_gram530_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram530_run0.bind (run row27686Orientation.signs 32 0x96436492647263727691976142317621619063a996b863b8b39898b661a5a693a953607295626352763286217621a940984021309610321086b998b661a592a3a69384939673a27382735273217380736072635276327032a621862176216321))).map Grid.toRows)
private def box27686_25_gram530_run32 : Option (Grid 12) := box27686_25_gram530_run32Rows.map Grid.ofRows
private theorem box27686_25_gram530_run32_eq : (box27686_25_gram530_run0.bind (run row27686Orientation.signs 32 0x96436492647263727691976142317621619063a996b863b8b39898b661a5a693a953607295626352763286217621a940984021309610321086b998b661a592a3a69384939673a27382735273217380736072635276327032a621862176216321)) = box27686_25_gram530_run32 := by decide +kernel

private def box27686_25_gram530_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram530_run32.bind (run row27686Orientation.signs 16 0x96436492647263727691976142317621619063a996b863b8b39898b661a5a693))).map Grid.toRows)
private def box27686_25_gram530_run64 : Option (Grid 12) := box27686_25_gram530_run64Rows.map Grid.ofRows
private theorem box27686_25_gram530_run64_eq : (box27686_25_gram530_run32.bind (run row27686Orientation.signs 16 0x96436492647263727691976142317621619063a996b863b8b39898b661a5a693)) = box27686_25_gram530_run64 := by decide +kernel

private theorem box27686_25_gram530_run : box27686_25_gram528_right.bind (run row27686Orientation.signs 80 0x96436492647263727691976142317621619063a996b863b8b39898b661a5a693a953607295626352763286217621a940984021309610321086b998b661a592a3a69384939673a27382735273217380736072635276327032a621862176216321a02198402130321086b961a596a3a6938493a2738273527321738073635270328471a6216321a94098402130321087a396a352732173a07380737653a3717031) = box27686_25_gram530_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0x96436492647263727691976142317621619063a996b863b8b39898b661a5a693a953607295626352763286217621a940984021309610321086b998b661a592a3a69384939673a27382735273217380736072635276327032a621862176216321a02198402130321086b961a596a3a6938493a2738273527321738073635270328471a6216321a94098402130321087a396a352732173a07380737653a3717031 box27686_25_gram530_run0_eq (run_from_eq row27686Orientation.signs 32 16 0x96436492647263727691976142317621619063a996b863b8b39898b661a5a693a953607295626352763286217621a940984021309610321086b998b661a592a3a69384939673a27382735273217380736072635276327032a621862176216321 box27686_25_gram530_run32_eq (box27686_25_gram530_run64_eq))

def box27686_25_gram530 : Tree 12 := .close 80 0x96436492647263727691976142317621619063a996b863b8b39898b661a5a693a953607295626352763286217621a940984021309610321086b998b661a592a3a69384939673a27382735273217380736072635276327032a621862176216321a02198402130321086b961a596a3a6938493a2738273527321738073635270328471a6216321a94098402130321087a396a352732173a07380737653a3717031
private theorem box27686_25_gram530_checked : box27686_25_gram530.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram528_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram530_run (by decide +kernel)

def box27686_25_gram528 : Tree 12 := .split 35 0x84939840849398408493a621984061a58493a653635296a15371a04163212130321061a5a675a97480a35273217380739853a65395436352703287a175a1a471a03121303210 3 7 (-36063676267790) box27686_25_gram529 box27686_25_gram530
private theorem box27686_25_gram528_checked : box27686_25_gram528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram527_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram528_run box27686_25_gram528_left_eq box27686_25_gram528_right_eq box27686_25_gram529_checked box27686_25_gram530_checked

private def box27686_25_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram527_right.bind (run row27686Orientation.signs 32 0x509696a56095a965957490a3a693a95397539562a62163216021961061a592a390a3a693a953607295626352605250415031a6217621a940961061a592a390a3a693a273527321736352605296a1547153715041a031a6216321a940321061a5a97452732173a65376536352703275a1a471a371a03121303210))).map Grid.toRows)
private def box27686_25_gram531_run0 : Option (Grid 12) := box27686_25_gram531_run0Rows.map Grid.ofRows
private theorem box27686_25_gram531_run0_eq : (box27686_25_gram527_right.bind (run row27686Orientation.signs 32 0x509696a56095a965957490a3a693a95397539562a62163216021961061a592a390a3a693a953607295626352605250415031a6217621a940961061a592a390a3a693a273527321736352605296a1547153715041a031a6216321a940321061a5a97452732173a65376536352703275a1a471a371a03121303210)) = box27686_25_gram531_run0 := by decide +kernel

private def box27686_25_gram531_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram531_run0.bind (run row27686Orientation.signs 29 0x509696a56095a965957490a3a693a95397539562a62163216021961061a592a390a3a693a953607295626352605250415031a6217621a9409610))).map Grid.toRows)
private def box27686_25_gram531_run32 : Option (Grid 12) := box27686_25_gram531_run32Rows.map Grid.ofRows
private theorem box27686_25_gram531_run32_eq : (box27686_25_gram531_run0.bind (run row27686Orientation.signs 29 0x509696a56095a965957490a3a693a95397539562a62163216021961061a592a390a3a693a953607295626352605250415031a6217621a9409610)) = box27686_25_gram531_run32 := by decide +kernel

private theorem box27686_25_gram531_run : box27686_25_gram527_right.bind (run row27686Orientation.signs 61 0x509696a56095a965957490a3a693a95397539562a62163216021961061a592a390a3a693a953607295626352605250415031a6217621a940961061a592a390a3a693a273527321736352605296a1547153715041a031a6216321a940321061a5a97452732173a65376536352703275a1a471a371a03121303210) = box27686_25_gram531_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x509696a56095a965957490a3a693a95397539562a62163216021961061a592a390a3a693a953607295626352605250415031a6217621a940961061a592a390a3a693a273527321736352605296a1547153715041a031a6216321a940321061a5a97452732173a65376536352703275a1a471a371a03121303210 box27686_25_gram531_run0_eq (box27686_25_gram531_run32_eq)

def box27686_25_gram531 : Tree 12 := .close 61 0x509696a56095a965957490a3a693a95397539562a62163216021961061a592a390a3a693a953607295626352605250415031a6217621a940961061a592a390a3a693a273527321736352605296a1547153715041a031a6216321a940321061a5a97452732173a65376536352703275a1a471a371a03121303210
private theorem box27686_25_gram531_checked : box27686_25_gram531.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram527_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram531_run (by decide +kernel)

def box27686_25_gram527 : Tree 12 := .split 33 0x21732130321052732173213032109741973150319140213032102173a073904384715371703140312130321087a38493217398539543914375a15471a37143717341 1 10 (126700631188467) box27686_25_gram528 box27686_25_gram531
private theorem box27686_25_gram527_checked : box27686_25_gram527.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram526_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram527_run box27686_25_gram527_left_eq box27686_25_gram527_right_eq box27686_25_gram528_checked box27686_25_gram531_checked

private def box27686_25_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram526_right.bind (run row27686Orientation.signs 4 0x3120217332717321))).map Grid.toRows)
private def box27686_25_gram532_run0 : Option (Grid 12) := box27686_25_gram532_run0Rows.map Grid.ofRows
private theorem box27686_25_gram532_run0_eq : (box27686_25_gram526_right.bind (run row27686Orientation.signs 4 0x3120217332717321)) = box27686_25_gram532_run0 := by decide +kernel

private theorem box27686_25_gram532_run : box27686_25_gram526_right.bind (run row27686Orientation.signs 4 0x3120217332717321) = box27686_25_gram532_run0 :=
  box27686_25_gram532_run0_eq

def box27686_25_gram532 : Tree 12 := .close 4 0x3120217332717321
private theorem box27686_25_gram532_checked : box27686_25_gram532.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram526_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram532_run (by decide +kernel)

def box27686_25_gram526 : Tree 12 := .split 1 0x6320 1 7 (-66442648403658) box27686_25_gram527 box27686_25_gram532
private theorem box27686_25_gram526_checked : box27686_25_gram526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram525_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram526_run box27686_25_gram526_left_eq box27686_25_gram526_right_eq box27686_25_gram527_checked box27686_25_gram532_checked

private def box27686_25_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram525_right.bind (run row27686Orientation.signs 32 0x9265957496a392a352a3a693a273a9539753637295629652635254715371a621762192a0a94021309610321061a5957475a392a352a390a3a273a1732173a073a953a6537653954391436352605273a1a4715471a371537143719741a03170314031a94021306320321075a352a371a3a273a1732173a07350739143713273a1a471a37153714371a0317031a32121303210))).map Grid.toRows)
private def box27686_25_gram533_run0 : Option (Grid 12) := box27686_25_gram533_run0Rows.map Grid.ofRows
private theorem box27686_25_gram533_run0_eq : (box27686_25_gram525_right.bind (run row27686Orientation.signs 32 0x9265957496a392a352a3a693a273a9539753637295629652635254715371a621762192a0a94021309610321061a5957475a392a352a390a3a273a1732173a073a953a6537653954391436352605273a1a4715471a371537143719741a03170314031a94021306320321075a352a371a3a273a1732173a07350739143713273a1a471a37153714371a0317031a32121303210)) = box27686_25_gram533_run0 := by decide +kernel

private def box27686_25_gram533_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram533_run0.bind (run row27686Orientation.signs 32 0x9265957496a392a352a3a693a273a9539753637295629652635254715371a621762192a0a94021309610321061a5957475a392a352a390a3a273a1732173a073a953a6537653954391436352605273a1a471))).map Grid.toRows)
private def box27686_25_gram533_run32 : Option (Grid 12) := box27686_25_gram533_run32Rows.map Grid.ofRows
private theorem box27686_25_gram533_run32_eq : (box27686_25_gram533_run0.bind (run row27686Orientation.signs 32 0x9265957496a392a352a3a693a273a9539753637295629652635254715371a621762192a0a94021309610321061a5957475a392a352a390a3a273a1732173a073a953a6537653954391436352605273a1a471)) = box27686_25_gram533_run32 := by decide +kernel

private def box27686_25_gram533_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram533_run32.bind (run row27686Orientation.signs 9 0x9265957496a392a352a3a693a273a9539753))).map Grid.toRows)
private def box27686_25_gram533_run64 : Option (Grid 12) := box27686_25_gram533_run64Rows.map Grid.ofRows
private theorem box27686_25_gram533_run64_eq : (box27686_25_gram533_run32.bind (run row27686Orientation.signs 9 0x9265957496a392a352a3a693a273a9539753)) = box27686_25_gram533_run64 := by decide +kernel

private theorem box27686_25_gram533_run : box27686_25_gram525_right.bind (run row27686Orientation.signs 73 0x9265957496a392a352a3a693a273a9539753637295629652635254715371a621762192a0a94021309610321061a5957475a392a352a390a3a273a1732173a073a953a6537653954391436352605273a1a4715471a371537143719741a03170314031a94021306320321075a352a371a3a273a1732173a07350739143713273a1a471a37153714371a0317031a32121303210) = box27686_25_gram533_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x9265957496a392a352a3a693a273a9539753637295629652635254715371a621762192a0a94021309610321061a5957475a392a352a390a3a273a1732173a073a953a6537653954391436352605273a1a4715471a371537143719741a03170314031a94021306320321075a352a371a3a273a1732173a07350739143713273a1a471a37153714371a0317031a32121303210 box27686_25_gram533_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x9265957496a392a352a3a693a273a9539753637295629652635254715371a621762192a0a94021309610321061a5957475a392a352a390a3a273a1732173a073a953a6537653954391436352605273a1a471 box27686_25_gram533_run32_eq (box27686_25_gram533_run64_eq))

def box27686_25_gram533 : Tree 12 := .close 73 0x9265957496a392a352a3a693a273a9539753637295629652635254715371a621762192a0a94021309610321061a5957475a392a352a390a3a273a1732173a073a953a6537653954391436352605273a1a4715471a371537143719741a03170314031a94021306320321075a352a371a3a273a1732173a07350739143713273a1a471a37153714371a0317031a32121303210
private theorem box27686_25_gram533_checked : box27686_25_gram533.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram525_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram533_run (by decide +kernel)

def box27686_25_gram525 : Tree 12 := .split 39 0x21737132213032104375957475a321735471a37153712130321075a3a17321737132a371537192302130321075a32173713253712130321075a3217321303210a273217321303210217397313270 1 10 (135538495237076) box27686_25_gram526 box27686_25_gram533
private theorem box27686_25_gram525_checked : box27686_25_gram525.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram523_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram525_run box27686_25_gram525_left_eq box27686_25_gram525_right_eq box27686_25_gram526_checked box27686_25_gram533_checked

def box27686_25_gram523 : Tree 12 := .split 6 0x213070323270a471a3717031 3 7 (-51155392891709) box27686_25_gram524 box27686_25_gram525
theorem box27686_25_gram523_checked : box27686_25_gram523.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram493_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram523_run box27686_25_gram523_left_eq box27686_25_gram523_right_eq box27686_25_gram524_checked box27686_25_gram525_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
