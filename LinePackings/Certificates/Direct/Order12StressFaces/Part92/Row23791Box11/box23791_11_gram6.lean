module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box11.Bounds

/-! # Gram checks for row 23791 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23791_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram5_left.bind (run row23791Orientation.signs 8 0x54812160605285328132502161203210))).map Grid.toRows)
private def box23791_11_gram6_run0 : Option (Grid 12) := box23791_11_gram6_run0Rows.map Grid.ofRows
private theorem box23791_11_gram6_run0_eq : (box23791_11_gram5_left.bind (run row23791Orientation.signs 8 0x54812160605285328132502161203210)) = box23791_11_gram6_run0 := by decide +kernel

private theorem box23791_11_gram6_run : box23791_11_gram5_left.bind (run row23791Orientation.signs 8 0x54812160605285328132502161203210) = box23791_11_gram6_run0 :=
  box23791_11_gram6_run0_eq

private def box23791_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram6_run0 0 0 0 7 (103199678194436) false).map Grid.toRows)
private def box23791_11_gram6_left : Option (Grid 12) := box23791_11_gram6_leftRows.map Grid.ofRows
private theorem box23791_11_gram6_left_eq : splitChild? row23791Orientation.signs box23791_11_gram6_run0 0 0 0 7 (103199678194436) false = box23791_11_gram6_left := by decide +kernel

private def box23791_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram6_run0 0 0 0 7 (103199678194436) true).map Grid.toRows)
private def box23791_11_gram6_right : Option (Grid 12) := box23791_11_gram6_rightRows.map Grid.ofRows
private theorem box23791_11_gram6_right_eq : splitChild? row23791Orientation.signs box23791_11_gram6_run0 0 0 0 7 (103199678194436) true = box23791_11_gram6_right := by decide +kernel

private def box23791_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram6_left.bind (run row23791Orientation.signs 5 0x81328261813264818261))).map Grid.toRows)
private def box23791_11_gram7_run0 : Option (Grid 12) := box23791_11_gram7_run0Rows.map Grid.ofRows
private theorem box23791_11_gram7_run0_eq : (box23791_11_gram6_left.bind (run row23791Orientation.signs 5 0x81328261813264818261)) = box23791_11_gram7_run0 := by decide +kernel

private theorem box23791_11_gram7_run : box23791_11_gram6_left.bind (run row23791Orientation.signs 5 0x81328261813264818261) = box23791_11_gram7_run0 :=
  box23791_11_gram7_run0_eq

private def box23791_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram7_run0 0 0 1 2 (73133916978265) false).map Grid.toRows)
private def box23791_11_gram7_left : Option (Grid 12) := box23791_11_gram7_leftRows.map Grid.ofRows
private theorem box23791_11_gram7_left_eq : splitChild? row23791Orientation.signs box23791_11_gram7_run0 0 0 1 2 (73133916978265) false = box23791_11_gram7_left := by decide +kernel

private def box23791_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram7_run0 0 0 1 2 (73133916978265) true).map Grid.toRows)
private def box23791_11_gram7_right : Option (Grid 12) := box23791_11_gram7_rightRows.map Grid.ofRows
private theorem box23791_11_gram7_right_eq : splitChild? row23791Orientation.signs box23791_11_gram7_run0 0 0 1 2 (73133916978265) true = box23791_11_gram7_right := by decide +kernel

private def box23791_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram7_left.bind (run row23791Orientation.signs 32 0xa693a362a342a391a671762143217620631071a9a697a297918692834273986373829762916271626052743281324361826142614351923164215021647054702160762073207410631091869283986373824382635260527532813282617351325153215021712061204210))).map Grid.toRows)
private def box23791_11_gram8_run0 : Option (Grid 12) := box23791_11_gram8_run0Rows.map Grid.ofRows
private theorem box23791_11_gram8_run0_eq : (box23791_11_gram7_left.bind (run row23791Orientation.signs 32 0xa693a362a342a391a671762143217620631071a9a697a297918692834273986373829762916271626052743281324361826142614351923164215021647054702160762073207410631091869283986373824382635260527532813282617351325153215021712061204210)) = box23791_11_gram8_run0 := by decide +kernel

private def box23791_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram8_run0.bind (run row23791Orientation.signs 22 0xa693a362a342a391a671762143217620631071a9a697a2979186928342739863738297629162716260527432))).map Grid.toRows)
private def box23791_11_gram8_run32 : Option (Grid 12) := box23791_11_gram8_run32Rows.map Grid.ofRows
private theorem box23791_11_gram8_run32_eq : (box23791_11_gram8_run0.bind (run row23791Orientation.signs 22 0xa693a362a342a391a671762143217620631071a9a697a2979186928342739863738297629162716260527432)) = box23791_11_gram8_run32 := by decide +kernel

private theorem box23791_11_gram8_run : box23791_11_gram7_left.bind (run row23791Orientation.signs 54 0xa693a362a342a391a671762143217620631071a9a697a297918692834273986373829762916271626052743281324361826142614351923164215021647054702160762073207410631091869283986373824382635260527532813282617351325153215021712061204210) = box23791_11_gram8_run32 :=
  run_from_eq row23791Orientation.signs 32 22 0xa693a362a342a391a671762143217620631071a9a697a297918692834273986373829762916271626052743281324361826142614351923164215021647054702160762073207410631091869283986373824382635260527532813282617351325153215021712061204210 box23791_11_gram8_run0_eq (box23791_11_gram8_run32_eq)

def box23791_11_gram8 : Tree 12 := .close 54 0xa693a362a342a391a671762143217620631071a9a697a297918692834273986373829762916271626052743281324361826142614351923164215021647054702160762073207410631091869283986373824382635260527532813282617351325153215021712061204210
private theorem box23791_11_gram8_checked : box23791_11_gram8.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box23791_11_gram8_run (by decide +kernel)

private def box23791_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram7_right.bind (run row23791Orientation.signs 32 0x916292318421642191869283738271829162753281328032438182618061425192319186928373829162813282619283986392536352615260525321502173203210))).map Grid.toRows)
private def box23791_11_gram9_run0 : Option (Grid 12) := box23791_11_gram9_run0Rows.map Grid.ofRows
private theorem box23791_11_gram9_run0_eq : (box23791_11_gram7_right.bind (run row23791Orientation.signs 32 0x916292318421642191869283738271829162753281328032438182618061425192319186928373829162813282619283986392536352615260525321502173203210)) = box23791_11_gram9_run0 := by decide +kernel

private def box23791_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram9_run0.bind (run row23791Orientation.signs 1 0x9162))).map Grid.toRows)
private def box23791_11_gram9_run32 : Option (Grid 12) := box23791_11_gram9_run32Rows.map Grid.ofRows
private theorem box23791_11_gram9_run32_eq : (box23791_11_gram9_run0.bind (run row23791Orientation.signs 1 0x9162)) = box23791_11_gram9_run32 := by decide +kernel

private theorem box23791_11_gram9_run : box23791_11_gram7_right.bind (run row23791Orientation.signs 33 0x916292318421642191869283738271829162753281328032438182618061425192319186928373829162813282619283986392536352615260525321502173203210) = box23791_11_gram9_run32 :=
  run_from_eq row23791Orientation.signs 32 1 0x916292318421642191869283738271829162753281328032438182618061425192319186928373829162813282619283986392536352615260525321502173203210 box23791_11_gram9_run0_eq (box23791_11_gram9_run32_eq)

private def box23791_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram9_run32 0 0 0 7 (92697542945324) false).map Grid.toRows)
private def box23791_11_gram9_left : Option (Grid 12) := box23791_11_gram9_leftRows.map Grid.ofRows
private theorem box23791_11_gram9_left_eq : splitChild? row23791Orientation.signs box23791_11_gram9_run32 0 0 0 7 (92697542945324) false = box23791_11_gram9_left := by decide +kernel

private def box23791_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram9_run32 0 0 0 7 (92697542945324) true).map Grid.toRows)
private def box23791_11_gram9_right : Option (Grid 12) := box23791_11_gram9_rightRows.map Grid.ofRows
private theorem box23791_11_gram9_right_eq : splitChild? row23791Orientation.signs box23791_11_gram9_run32 0 0 0 7 (92697542945324) true = box23791_11_gram9_right := by decide +kernel

private def box23791_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram9_left.bind (run row23791Orientation.signs 28 0x731071a991a7a17671a4a18274324251a841543184214321a8b7a697a2974273976276814281437174514351748054708720762073207120))).map Grid.toRows)
private def box23791_11_gram10_run0 : Option (Grid 12) := box23791_11_gram10_run0Rows.map Grid.ofRows
private theorem box23791_11_gram10_run0_eq : (box23791_11_gram9_left.bind (run row23791Orientation.signs 28 0x731071a991a7a17671a4a18274324251a841543184214321a8b7a697a2974273976276814281437174514351748054708720762073207120)) = box23791_11_gram10_run0 := by decide +kernel

private theorem box23791_11_gram10_run : box23791_11_gram9_left.bind (run row23791Orientation.signs 28 0x731071a991a7a17671a4a18274324251a841543184214321a8b7a697a2974273976276814281437174514351748054708720762073207120) = box23791_11_gram10_run0 :=
  box23791_11_gram10_run0_eq

def box23791_11_gram10 : Tree 12 := .close 28 0x731071a991a7a17671a4a18274324251a841543184214321a8b7a697a2974273976276814281437174514351748054708720762073207120
private theorem box23791_11_gram10_checked : box23791_11_gram10.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box23791_11_gram10_run (by decide +kernel)

private def box23791_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram9_right.bind (run row23791Orientation.signs 15 0x743243515470a8b7a697a297976274324281876142515470746076207120))).map Grid.toRows)
private def box23791_11_gram11_run0 : Option (Grid 12) := box23791_11_gram11_run0Rows.map Grid.ofRows
private theorem box23791_11_gram11_run0_eq : (box23791_11_gram9_right.bind (run row23791Orientation.signs 15 0x743243515470a8b7a697a297976274324281876142515470746076207120)) = box23791_11_gram11_run0 := by decide +kernel

private theorem box23791_11_gram11_run : box23791_11_gram9_right.bind (run row23791Orientation.signs 15 0x743243515470a8b7a697a297976274324281876142515470746076207120) = box23791_11_gram11_run0 :=
  box23791_11_gram11_run0_eq

private def box23791_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram11_run0 0 0 1 2 (79657892835730) false).map Grid.toRows)
private def box23791_11_gram11_left : Option (Grid 12) := box23791_11_gram11_leftRows.map Grid.ofRows
private theorem box23791_11_gram11_left_eq : splitChild? row23791Orientation.signs box23791_11_gram11_run0 0 0 1 2 (79657892835730) false = box23791_11_gram11_left := by decide +kernel

private def box23791_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram11_run0 0 0 1 2 (79657892835730) true).map Grid.toRows)
private def box23791_11_gram11_right : Option (Grid 12) := box23791_11_gram11_rightRows.map Grid.ofRows
private theorem box23791_11_gram11_right_eq : splitChild? row23791Orientation.signs box23791_11_gram11_run0 0 0 1 2 (79657892835730) true = box23791_11_gram11_right := by decide +kernel

private def box23791_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram11_left.bind (run row23791Orientation.signs 29 0xa096a076a693a372a391a671a071a2419031762091a7a297a17642737453a692a182a87297626152605276814371425192315021732071203210))).map Grid.toRows)
private def box23791_11_gram12_run0 : Option (Grid 12) := box23791_11_gram12_run0Rows.map Grid.ofRows
private theorem box23791_11_gram12_run0_eq : (box23791_11_gram11_left.bind (run row23791Orientation.signs 29 0xa096a076a693a372a391a671a071a2419031762091a7a297a17642737453a692a182a87297626152605276814371425192315021732071203210)) = box23791_11_gram12_run0 := by decide +kernel

private theorem box23791_11_gram12_run : box23791_11_gram11_left.bind (run row23791Orientation.signs 29 0xa096a076a693a372a391a671a071a2419031762091a7a297a17642737453a692a182a87297626152605276814371425192315021732071203210) = box23791_11_gram12_run0 :=
  box23791_11_gram12_run0_eq

def box23791_11_gram12 : Tree 12 := .close 29 0xa096a076a693a372a391a671a071a2419031762091a7a297a17642737453a692a182a87297626152605276814371425192315021732071203210
private theorem box23791_11_gram12_checked : box23791_11_gram12.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box23791_11_gram12_run (by decide +kernel)

private def box23791_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram11_right.bind (run row23791Orientation.signs 32 0x91a7a197918671a4a1939762a342743281328261425192314321762091a7a2979186a176928354734273986397537382a182a872956263526152605275327432813243718261923153215021732071203210))).map Grid.toRows)
private def box23791_11_gram13_run0 : Option (Grid 12) := box23791_11_gram13_run0Rows.map Grid.ofRows
private theorem box23791_11_gram13_run0_eq : (box23791_11_gram11_right.bind (run row23791Orientation.signs 32 0x91a7a197918671a4a1939762a342743281328261425192314321762091a7a2979186a176928354734273986397537382a182a872956263526152605275327432813243718261923153215021732071203210)) = box23791_11_gram13_run0 := by decide +kernel

private def box23791_11_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram13_run0.bind (run row23791Orientation.signs 9 0x91a7a197918671a4a1939762a34274328132))).map Grid.toRows)
private def box23791_11_gram13_run32 : Option (Grid 12) := box23791_11_gram13_run32Rows.map Grid.ofRows
private theorem box23791_11_gram13_run32_eq : (box23791_11_gram13_run0.bind (run row23791Orientation.signs 9 0x91a7a197918671a4a1939762a34274328132)) = box23791_11_gram13_run32 := by decide +kernel

private theorem box23791_11_gram13_run : box23791_11_gram11_right.bind (run row23791Orientation.signs 41 0x91a7a197918671a4a1939762a342743281328261425192314321762091a7a2979186a176928354734273986397537382a182a872956263526152605275327432813243718261923153215021732071203210) = box23791_11_gram13_run32 :=
  run_from_eq row23791Orientation.signs 32 9 0x91a7a197918671a4a1939762a342743281328261425192314321762091a7a2979186a176928354734273986397537382a182a872956263526152605275327432813243718261923153215021732071203210 box23791_11_gram13_run0_eq (box23791_11_gram13_run32_eq)

def box23791_11_gram13 : Tree 12 := .close 41 0x91a7a197918671a4a1939762a342743281328261425192314321762091a7a2979186a176928354734273986397537382a182a872956263526152605275327432813243718261923153215021732071203210
private theorem box23791_11_gram13_checked : box23791_11_gram13.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box23791_11_gram13_run (by decide +kernel)

def box23791_11_gram11 : Tree 12 := .split 15 0x743243515470a8b7a697a297976274324281876142515470746076207120 1 2 (79657892835730) box23791_11_gram12 box23791_11_gram13
private theorem box23791_11_gram11_checked : box23791_11_gram11.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box23791_11_gram11_run box23791_11_gram11_left_eq box23791_11_gram11_right_eq box23791_11_gram12_checked box23791_11_gram13_checked

def box23791_11_gram9 : Tree 12 := .split 33 0x916292318421642191869283738271829162753281328032438182618061425192319186928373829162813282619283986392536352615260525321502173203210 0 7 (92697542945324) box23791_11_gram10 box23791_11_gram11
private theorem box23791_11_gram9_checked : box23791_11_gram9.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box23791_11_gram9_run box23791_11_gram9_left_eq box23791_11_gram9_right_eq box23791_11_gram10_checked box23791_11_gram11_checked

def box23791_11_gram7 : Tree 12 := .split 5 0x81328261813264818261 1 2 (73133916978265) box23791_11_gram8 box23791_11_gram9
private theorem box23791_11_gram7_checked : box23791_11_gram7.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box23791_11_gram7_run box23791_11_gram7_left_eq box23791_11_gram7_right_eq box23791_11_gram8_checked box23791_11_gram9_checked

private theorem box23791_11_gram14_run : box23791_11_gram6_right.bind (run row23791Orientation.signs 0 0x0) = box23791_11_gram6_right :=
  run_from_zero row23791Orientation.signs 0 box23791_11_gram6_right

private def box23791_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram6_right 0 0 1 2 (73133916978265) false).map Grid.toRows)
private def box23791_11_gram14_left : Option (Grid 12) := box23791_11_gram14_leftRows.map Grid.ofRows
private theorem box23791_11_gram14_left_eq : splitChild? row23791Orientation.signs box23791_11_gram6_right 0 0 1 2 (73133916978265) false = box23791_11_gram14_left := by decide +kernel

private def box23791_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram6_right 0 0 1 2 (73133916978265) true).map Grid.toRows)
private def box23791_11_gram14_right : Option (Grid 12) := box23791_11_gram14_rightRows.map Grid.ofRows
private theorem box23791_11_gram14_right_eq : splitChild? row23791Orientation.signs box23791_11_gram6_right 0 0 1 2 (73133916978265) true = box23791_11_gram14_right := by decide +kernel

private def box23791_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram14_left.bind (run row23791Orientation.signs 32 0x32a773a6a396a296a692a281a671a890a297a8968296a176a076928390839863a692a0729762806192317160216076206310a297918692839863976260528132826192315021216076207320631091869283986363526052813282613251632150216120))).map Grid.toRows)
private def box23791_11_gram15_run0 : Option (Grid 12) := box23791_11_gram15_run0Rows.map Grid.ofRows
private theorem box23791_11_gram15_run0_eq : (box23791_11_gram14_left.bind (run row23791Orientation.signs 32 0x32a773a6a396a296a692a281a671a890a297a8968296a176a076928390839863a692a0729762806192317160216076206310a297918692839863976260528132826192315021216076207320631091869283986363526052813282613251632150216120)) = box23791_11_gram15_run0 := by decide +kernel

private def box23791_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram15_run0.bind (run row23791Orientation.signs 18 0x32a773a6a396a296a692a281a671a890a297a8968296a176a076928390839863a692a072))).map Grid.toRows)
private def box23791_11_gram15_run32 : Option (Grid 12) := box23791_11_gram15_run32Rows.map Grid.ofRows
private theorem box23791_11_gram15_run32_eq : (box23791_11_gram15_run0.bind (run row23791Orientation.signs 18 0x32a773a6a396a296a692a281a671a890a297a8968296a176a076928390839863a692a072)) = box23791_11_gram15_run32 := by decide +kernel

private theorem box23791_11_gram15_run : box23791_11_gram14_left.bind (run row23791Orientation.signs 50 0x32a773a6a396a296a692a281a671a890a297a8968296a176a076928390839863a692a0729762806192317160216076206310a297918692839863976260528132826192315021216076207320631091869283986363526052813282613251632150216120) = box23791_11_gram15_run32 :=
  run_from_eq row23791Orientation.signs 32 18 0x32a773a6a396a296a692a281a671a890a297a8968296a176a076928390839863a692a0729762806192317160216076206310a297918692839863976260528132826192315021216076207320631091869283986363526052813282613251632150216120 box23791_11_gram15_run0_eq (box23791_11_gram15_run32_eq)

def box23791_11_gram15 : Tree 12 := .close 50 0x32a773a6a396a296a692a281a671a890a297a8968296a176a076928390839863a692a0729762806192317160216076206310a297918692839863976260528132826192315021216076207320631091869283986363526052813282613251632150216120
private theorem box23791_11_gram15_checked : box23791_11_gram15.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box23791_11_gram15_run (by decide +kernel)

private def box23791_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram14_right.bind (run row23791Orientation.signs 25 0x9283916285328132826192319186813264815481826164109283986363526152605285327532813282616321502173203210))).map Grid.toRows)
private def box23791_11_gram16_run0 : Option (Grid 12) := box23791_11_gram16_run0Rows.map Grid.ofRows
private theorem box23791_11_gram16_run0_eq : (box23791_11_gram14_right.bind (run row23791Orientation.signs 25 0x9283916285328132826192319186813264815481826164109283986363526152605285327532813282616321502173203210)) = box23791_11_gram16_run0 := by decide +kernel

private theorem box23791_11_gram16_run : box23791_11_gram14_right.bind (run row23791Orientation.signs 25 0x9283916285328132826192319186813264815481826164109283986363526152605285327532813282616321502173203210) = box23791_11_gram16_run0 :=
  box23791_11_gram16_run0_eq

private def box23791_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram16_run0 0 0 0 7 (113701813443548) false).map Grid.toRows)
private def box23791_11_gram16_left : Option (Grid 12) := box23791_11_gram16_leftRows.map Grid.ofRows
private theorem box23791_11_gram16_left_eq : splitChild? row23791Orientation.signs box23791_11_gram16_run0 0 0 0 7 (113701813443548) false = box23791_11_gram16_left := by decide +kernel

private def box23791_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram16_run0 0 0 0 7 (113701813443548) true).map Grid.toRows)
private def box23791_11_gram16_right : Option (Grid 12) := box23791_11_gram16_rightRows.map Grid.ofRows
private theorem box23791_11_gram16_right_eq : splitChild? row23791Orientation.signs box23791_11_gram16_run0 0 0 0 7 (113701813443548) true = box23791_11_gram16_right := by decide +kernel

private def box23791_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram16_left.bind (run row23791Orientation.signs 16 0x4381428184717451548184717460642175328761425154707460762073207120))).map Grid.toRows)
private def box23791_11_gram17_run0 : Option (Grid 12) := box23791_11_gram17_run0Rows.map Grid.ofRows
private theorem box23791_11_gram17_run0_eq : (box23791_11_gram16_left.bind (run row23791Orientation.signs 16 0x4381428184717451548184717460642175328761425154707460762073207120)) = box23791_11_gram17_run0 := by decide +kernel

private theorem box23791_11_gram17_run : box23791_11_gram16_left.bind (run row23791Orientation.signs 16 0x4381428184717451548184717460642175328761425154707460762073207120) = box23791_11_gram17_run0 :=
  box23791_11_gram17_run0_eq

private def box23791_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram17_run0 0 0 1 2 (79657892835730) false).map Grid.toRows)
private def box23791_11_gram17_left : Option (Grid 12) := box23791_11_gram17_leftRows.map Grid.ofRows
private theorem box23791_11_gram17_left_eq : splitChild? row23791Orientation.signs box23791_11_gram17_run0 0 0 1 2 (79657892835730) false = box23791_11_gram17_left := by decide +kernel

private def box23791_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram17_run0 0 0 1 2 (79657892835730) true).map Grid.toRows)
private def box23791_11_gram17_right : Option (Grid 12) := box23791_11_gram17_rightRows.map Grid.ofRows
private theorem box23791_11_gram17_right_eq : splitChild? row23791Orientation.signs box23791_11_gram17_run0 0 0 1 2 (79657892835730) true = box23791_11_gram17_right := by decide +kernel

private def box23791_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram17_left.bind (run row23791Orientation.signs 32 0xa096a076a693a372a391a671a071a2419031a176a692a2979186928342739863975395629162635261526052753243719231762163215321432150217320712042103210))).map Grid.toRows)
private def box23791_11_gram18_run0 : Option (Grid 12) := box23791_11_gram18_run0Rows.map Grid.ofRows
private theorem box23791_11_gram18_run0_eq : (box23791_11_gram17_left.bind (run row23791Orientation.signs 32 0xa096a076a693a372a391a671a071a2419031a176a692a2979186928342739863975395629162635261526052753243719231762163215321432150217320712042103210)) = box23791_11_gram18_run0 := by decide +kernel

private def box23791_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram18_run0.bind (run row23791Orientation.signs 2 0xa096a076))).map Grid.toRows)
private def box23791_11_gram18_run32 : Option (Grid 12) := box23791_11_gram18_run32Rows.map Grid.ofRows
private theorem box23791_11_gram18_run32_eq : (box23791_11_gram18_run0.bind (run row23791Orientation.signs 2 0xa096a076)) = box23791_11_gram18_run32 := by decide +kernel

private theorem box23791_11_gram18_run : box23791_11_gram17_left.bind (run row23791Orientation.signs 34 0xa096a076a693a372a391a671a071a2419031a176a692a2979186928342739863975395629162635261526052753243719231762163215321432150217320712042103210) = box23791_11_gram18_run32 :=
  run_from_eq row23791Orientation.signs 32 2 0xa096a076a693a372a391a671a071a2419031a176a692a2979186928342739863975395629162635261526052753243719231762163215321432150217320712042103210 box23791_11_gram18_run0_eq (box23791_11_gram18_run32_eq)

def box23791_11_gram18 : Tree 12 := .close 34 0xa096a076a693a372a391a671a071a2419031a176a692a2979186928342739863975395629162635261526052753243719231762163215321432150217320712042103210
private theorem box23791_11_gram18_checked : box23791_11_gram18.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box23791_11_gram18_run (by decide +kernel)

private def box23791_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram17_right.bind (run row23791Orientation.signs 32 0xa693a372736276a1a391a671a241a69091a7a697a297a176a0764273a692a0729762425192319031632143217620a2979186928354734273986397539562916263526152605275324371a071923153215021732071203210))).map Grid.toRows)
private def box23791_11_gram19_run0 : Option (Grid 12) := box23791_11_gram19_run0Rows.map Grid.ofRows
private theorem box23791_11_gram19_run0_eq : (box23791_11_gram17_right.bind (run row23791Orientation.signs 32 0xa693a372736276a1a391a671a241a69091a7a697a297a176a0764273a692a0729762425192319031632143217620a2979186928354734273986397539562916263526152605275324371a071923153215021732071203210)) = box23791_11_gram19_run0 := by decide +kernel

private def box23791_11_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram19_run0.bind (run row23791Orientation.signs 12 0xa693a372736276a1a391a671a241a69091a7a697a297a176))).map Grid.toRows)
private def box23791_11_gram19_run32 : Option (Grid 12) := box23791_11_gram19_run32Rows.map Grid.ofRows
private theorem box23791_11_gram19_run32_eq : (box23791_11_gram19_run0.bind (run row23791Orientation.signs 12 0xa693a372736276a1a391a671a241a69091a7a697a297a176)) = box23791_11_gram19_run32 := by decide +kernel

private theorem box23791_11_gram19_run : box23791_11_gram17_right.bind (run row23791Orientation.signs 44 0xa693a372736276a1a391a671a241a69091a7a697a297a176a0764273a692a0729762425192319031632143217620a2979186928354734273986397539562916263526152605275324371a071923153215021732071203210) = box23791_11_gram19_run32 :=
  run_from_eq row23791Orientation.signs 32 12 0xa693a372736276a1a391a671a241a69091a7a697a297a176a0764273a692a0729762425192319031632143217620a2979186928354734273986397539562916263526152605275324371a071923153215021732071203210 box23791_11_gram19_run0_eq (box23791_11_gram19_run32_eq)

def box23791_11_gram19 : Tree 12 := .close 44 0xa693a372736276a1a391a671a241a69091a7a697a297a176a0764273a692a0729762425192319031632143217620a2979186928354734273986397539562916263526152605275324371a071923153215021732071203210
private theorem box23791_11_gram19_checked : box23791_11_gram19.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box23791_11_gram19_run (by decide +kernel)

def box23791_11_gram17 : Tree 12 := .split 16 0x4381428184717451548184717460642175328761425154707460762073207120 1 2 (79657892835730) box23791_11_gram18 box23791_11_gram19
private theorem box23791_11_gram17_checked : box23791_11_gram17.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box23791_11_gram17_run box23791_11_gram17_left_eq box23791_11_gram17_right_eq box23791_11_gram18_checked box23791_11_gram19_checked

private def box23791_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram16_right.bind (run row23791Orientation.signs 5 0xb287b184873274607620))).map Grid.toRows)
private def box23791_11_gram20_run0 : Option (Grid 12) := box23791_11_gram20_run0Rows.map Grid.ofRows
private theorem box23791_11_gram20_run0_eq : (box23791_11_gram16_right.bind (run row23791Orientation.signs 5 0xb287b184873274607620)) = box23791_11_gram20_run0 := by decide +kernel

private theorem box23791_11_gram20_run : box23791_11_gram16_right.bind (run row23791Orientation.signs 5 0xb287b184873274607620) = box23791_11_gram20_run0 :=
  box23791_11_gram20_run0_eq

private def box23791_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram20_run0 0 0 1 2 (79657892835730) false).map Grid.toRows)
private def box23791_11_gram20_left : Option (Grid 12) := box23791_11_gram20_leftRows.map Grid.ofRows
private theorem box23791_11_gram20_left_eq : splitChild? row23791Orientation.signs box23791_11_gram20_run0 0 0 1 2 (79657892835730) false = box23791_11_gram20_left := by decide +kernel

private def box23791_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram20_run0 0 0 1 2 (79657892835730) true).map Grid.toRows)
private def box23791_11_gram20_right : Option (Grid 12) := box23791_11_gram20_rightRows.map Grid.ofRows
private theorem box23791_11_gram20_right_eq : splitChild? row23791Orientation.signs box23791_11_gram20_run0 0 0 1 2 (79657892835730) true = box23791_11_gram20_right := by decide +kernel

private def box23791_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram20_left.bind (run row23791Orientation.signs 17 0x92a7a297a2969283986397539562a671635261527532923176217321532171203210))).map Grid.toRows)
private def box23791_11_gram21_run0 : Option (Grid 12) := box23791_11_gram21_run0Rows.map Grid.ofRows
private theorem box23791_11_gram21_run0_eq : (box23791_11_gram20_left.bind (run row23791Orientation.signs 17 0x92a7a297a2969283986397539562a671635261527532923176217321532171203210)) = box23791_11_gram21_run0 := by decide +kernel

private theorem box23791_11_gram21_run : box23791_11_gram20_left.bind (run row23791Orientation.signs 17 0x92a7a297a2969283986397539562a671635261527532923176217321532171203210) = box23791_11_gram21_run0 :=
  box23791_11_gram21_run0_eq

def box23791_11_gram21 : Tree 12 := .close 17 0x92a7a297a2969283986397539562a671635261527532923176217321532171203210
private theorem box23791_11_gram21_checked : box23791_11_gram21.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box23791_11_gram21_run (by decide +kernel)

private def box23791_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram20_right.bind (run row23791Orientation.signs 31 0x71b4b18484b2b182843282617451425143215473b2734273b38281324371826174514321b273b382615275328132438142818471b2718261732071203210))).map Grid.toRows)
private def box23791_11_gram22_run0 : Option (Grid 12) := box23791_11_gram22_run0Rows.map Grid.ofRows
private theorem box23791_11_gram22_run0_eq : (box23791_11_gram20_right.bind (run row23791Orientation.signs 31 0x71b4b18484b2b182843282617451425143215473b2734273b38281324371826174514321b273b382615275328132438142818471b2718261732071203210)) = box23791_11_gram22_run0 := by decide +kernel

private theorem box23791_11_gram22_run : box23791_11_gram20_right.bind (run row23791Orientation.signs 31 0x71b4b18484b2b182843282617451425143215473b2734273b38281324371826174514321b273b382615275328132438142818471b2718261732071203210) = box23791_11_gram22_run0 :=
  box23791_11_gram22_run0_eq

def box23791_11_gram22 : Tree 12 := .close 31 0x71b4b18484b2b182843282617451425143215473b2734273b38281324371826174514321b273b382615275328132438142818471b2718261732071203210
private theorem box23791_11_gram22_checked : box23791_11_gram22.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box23791_11_gram22_run (by decide +kernel)

def box23791_11_gram20 : Tree 12 := .split 5 0xb287b184873274607620 1 2 (79657892835730) box23791_11_gram21 box23791_11_gram22
private theorem box23791_11_gram20_checked : box23791_11_gram20.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box23791_11_gram20_run box23791_11_gram20_left_eq box23791_11_gram20_right_eq box23791_11_gram21_checked box23791_11_gram22_checked

def box23791_11_gram16 : Tree 12 := .split 25 0x9283916285328132826192319186813264815481826164109283986363526152605285327532813282616321502173203210 0 7 (113701813443548) box23791_11_gram17 box23791_11_gram20
private theorem box23791_11_gram16_checked : box23791_11_gram16.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box23791_11_gram16_run box23791_11_gram16_left_eq box23791_11_gram16_right_eq box23791_11_gram17_checked box23791_11_gram20_checked

def box23791_11_gram14 : Tree 12 := .split 0 0x0 1 2 (73133916978265) box23791_11_gram15 box23791_11_gram16
private theorem box23791_11_gram14_checked : box23791_11_gram14.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box23791_11_gram14_run box23791_11_gram14_left_eq box23791_11_gram14_right_eq box23791_11_gram15_checked box23791_11_gram16_checked

def box23791_11_gram6 : Tree 12 := .split 8 0x54812160605285328132502161203210 0 7 (103199678194436) box23791_11_gram7 box23791_11_gram14
theorem box23791_11_gram6_checked : box23791_11_gram6.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box23791_11_gram6_run box23791_11_gram6_left_eq box23791_11_gram6_right_eq box23791_11_gram7_checked box23791_11_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
