module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box00.Bounds

/-! # Gram checks for row 18909 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_0_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram52_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
private def box18909_0_gram53_run0 : Option (Grid 12) := box18909_0_gram53_run0Rows.map Grid.ofRows
private theorem box18909_0_gram53_run0_eq : (box18909_0_gram52_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_0_gram53_run0 := by decide +kernel

private theorem box18909_0_gram53_run : box18909_0_gram52_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_0_gram53_run0 :=
  box18909_0_gram53_run0_eq

private def box18909_0_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram53_run0 0 0 5 9 (124292131617894) false).map Grid.toRows)
private def box18909_0_gram53_left : Option (Grid 12) := box18909_0_gram53_leftRows.map Grid.ofRows
private theorem box18909_0_gram53_left_eq : splitChild? row18909Orientation.signs box18909_0_gram53_run0 0 0 5 9 (124292131617894) false = box18909_0_gram53_left := by decide +kernel

private def box18909_0_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram53_run0 0 0 5 9 (124292131617894) true).map Grid.toRows)
private def box18909_0_gram53_right : Option (Grid 12) := box18909_0_gram53_rightRows.map Grid.ofRows
private theorem box18909_0_gram53_right_eq : splitChild? row18909Orientation.signs box18909_0_gram53_run0 0 0 5 9 (124292131617894) true = box18909_0_gram53_right := by decide +kernel

private theorem box18909_0_gram54_run : box18909_0_gram53_left.bind (run row18909Orientation.signs 0 0x0) = box18909_0_gram53_left :=
  run_from_zero row18909Orientation.signs 0 box18909_0_gram53_left

private def box18909_0_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram53_left 0 0 1 9 (77467955121219) false).map Grid.toRows)
private def box18909_0_gram54_left : Option (Grid 12) := box18909_0_gram54_leftRows.map Grid.ofRows
private theorem box18909_0_gram54_left_eq : splitChild? row18909Orientation.signs box18909_0_gram53_left 0 0 1 9 (77467955121219) false = box18909_0_gram54_left := by decide +kernel

private def box18909_0_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram53_left 0 0 1 9 (77467955121219) true).map Grid.toRows)
private def box18909_0_gram54_right : Option (Grid 12) := box18909_0_gram54_rightRows.map Grid.ofRows
private theorem box18909_0_gram54_right_eq : splitChild? row18909Orientation.signs box18909_0_gram53_left 0 0 1 9 (77467955121219) true = box18909_0_gram54_right := by decide +kernel

private theorem box18909_0_gram55_run : box18909_0_gram54_left.bind (run row18909Orientation.signs 0 0x0) = box18909_0_gram54_left :=
  run_from_zero row18909Orientation.signs 0 box18909_0_gram54_left

private def box18909_0_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram54_left 0 0 3 9 (-156520458802562) false).map Grid.toRows)
private def box18909_0_gram55_left : Option (Grid 12) := box18909_0_gram55_leftRows.map Grid.ofRows
private theorem box18909_0_gram55_left_eq : splitChild? row18909Orientation.signs box18909_0_gram54_left 0 0 3 9 (-156520458802562) false = box18909_0_gram55_left := by decide +kernel

private def box18909_0_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram54_left 0 0 3 9 (-156520458802562) true).map Grid.toRows)
private def box18909_0_gram55_right : Option (Grid 12) := box18909_0_gram55_rightRows.map Grid.ofRows
private theorem box18909_0_gram55_right_eq : splitChild? row18909Orientation.signs box18909_0_gram54_left 0 0 3 9 (-156520458802562) true = box18909_0_gram55_right := by decide +kernel

private def box18909_0_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram55_left.bind (run row18909Orientation.signs 32 0x7291a9717230b198b986a1957093a073a35292a1a291a971903186909130a195a971a195a97198319031a195b1847093a9719130b498a397a17560327591a97198319031803191306397819390839253))).map Grid.toRows)
private def box18909_0_gram56_run0 : Option (Grid 12) := box18909_0_gram56_run0Rows.map Grid.ofRows
private theorem box18909_0_gram56_run0_eq : (box18909_0_gram55_left.bind (run row18909Orientation.signs 32 0x7291a9717230b198b986a1957093a073a35292a1a291a971903186909130a195a971a195a97198319031a195b1847093a9719130b498a397a17560327591a97198319031803191306397819390839253)) = box18909_0_gram56_run0 := by decide +kernel

private def box18909_0_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram56_run0.bind (run row18909Orientation.signs 8 0x7291a9717230b198b986a1957093a073))).map Grid.toRows)
private def box18909_0_gram56_run32 : Option (Grid 12) := box18909_0_gram56_run32Rows.map Grid.ofRows
private theorem box18909_0_gram56_run32_eq : (box18909_0_gram56_run0.bind (run row18909Orientation.signs 8 0x7291a9717230b198b986a1957093a073)) = box18909_0_gram56_run32 := by decide +kernel

private theorem box18909_0_gram56_run : box18909_0_gram55_left.bind (run row18909Orientation.signs 40 0x7291a9717230b198b986a1957093a073a35292a1a291a971903186909130a195a971a195a97198319031a195b1847093a9719130b498a397a17560327591a97198319031803191306397819390839253) = box18909_0_gram56_run32 :=
  run_from_eq row18909Orientation.signs 32 8 0x7291a9717230b198b986a1957093a073a35292a1a291a971903186909130a195a971a195a97198319031a195b1847093a9719130b498a397a17560327591a97198319031803191306397819390839253 box18909_0_gram56_run0_eq (box18909_0_gram56_run32_eq)

private def box18909_0_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram56_run32 0 0 5 9 (85540618340072) false).map Grid.toRows)
private def box18909_0_gram56_left : Option (Grid 12) := box18909_0_gram56_leftRows.map Grid.ofRows
private theorem box18909_0_gram56_left_eq : splitChild? row18909Orientation.signs box18909_0_gram56_run32 0 0 5 9 (85540618340072) false = box18909_0_gram56_left := by decide +kernel

private def box18909_0_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram56_run32 0 0 5 9 (85540618340072) true).map Grid.toRows)
private def box18909_0_gram56_right : Option (Grid 12) := box18909_0_gram56_rightRows.map Grid.ofRows
private theorem box18909_0_gram56_right_eq : splitChild? row18909Orientation.signs box18909_0_gram56_run32 0 0 5 9 (85540618340072) true = box18909_0_gram56_right := by decide +kernel

private def box18909_0_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram56_left.bind (run row18909Orientation.signs 24 0x907272b1b7a121a07210b296a1957293709392739253a052b9a172a1a971a231a0319031a39772a5a195938585917591))).map Grid.toRows)
private def box18909_0_gram57_run0 : Option (Grid 12) := box18909_0_gram57_run0Rows.map Grid.ofRows
private theorem box18909_0_gram57_run0_eq : (box18909_0_gram56_left.bind (run row18909Orientation.signs 24 0x907272b1b7a121a07210b296a1957293709392739253a052b9a172a1a971a231a0319031a39772a5a195938585917591)) = box18909_0_gram57_run0 := by decide +kernel

private theorem box18909_0_gram57_run : box18909_0_gram56_left.bind (run row18909Orientation.signs 24 0x907272b1b7a121a07210b296a1957293709392739253a052b9a172a1a971a231a0319031a39772a5a195938585917591) = box18909_0_gram57_run0 :=
  box18909_0_gram57_run0_eq

def box18909_0_gram57 : Tree 12 := .close 24 0x907272b1b7a121a07210b296a1957293709392739253a052b9a172a1a971a231a0319031a39772a5a195938585917591
private theorem box18909_0_gram57_checked : box18909_0_gram57.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram56_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram57_run (by decide +kernel)

private def box18909_0_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram56_right.bind (run row18909Orientation.signs 5 0xa397a352a291a9519251))).map Grid.toRows)
private def box18909_0_gram58_run0 : Option (Grid 12) := box18909_0_gram58_run0Rows.map Grid.ofRows
private theorem box18909_0_gram58_run0_eq : (box18909_0_gram56_right.bind (run row18909Orientation.signs 5 0xa397a352a291a9519251)) = box18909_0_gram58_run0 := by decide +kernel

private theorem box18909_0_gram58_run : box18909_0_gram56_right.bind (run row18909Orientation.signs 5 0xa397a352a291a9519251) = box18909_0_gram58_run0 :=
  box18909_0_gram58_run0_eq

def box18909_0_gram58 : Tree 12 := .close 5 0xa397a352a291a9519251
private theorem box18909_0_gram58_checked : box18909_0_gram58.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram56_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram58_run (by decide +kernel)

def box18909_0_gram56 : Tree 12 := .split 40 0x7291a9717230b198b986a1957093a073a35292a1a291a971903186909130a195a971a195a97198319031a195b1847093a9719130b498a397a17560327591a97198319031803191306397819390839253 5 9 (85540618340072) box18909_0_gram57 box18909_0_gram58
private theorem box18909_0_gram56_checked : box18909_0_gram56.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram55_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram56_run box18909_0_gram56_left_eq box18909_0_gram56_right_eq box18909_0_gram57_checked box18909_0_gram58_checked

private theorem box18909_0_gram59_run : box18909_0_gram55_right.bind (run row18909Orientation.signs 0 0x0) = box18909_0_gram55_right :=
  run_from_zero row18909Orientation.signs 0 box18909_0_gram55_right

private def box18909_0_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram55_right 0 0 5 9 (85540618340072) false).map Grid.toRows)
private def box18909_0_gram59_left : Option (Grid 12) := box18909_0_gram59_leftRows.map Grid.ofRows
private theorem box18909_0_gram59_left_eq : splitChild? row18909Orientation.signs box18909_0_gram55_right 0 0 5 9 (85540618340072) false = box18909_0_gram59_left := by decide +kernel

private def box18909_0_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram55_right 0 0 5 9 (85540618340072) true).map Grid.toRows)
private def box18909_0_gram59_right : Option (Grid 12) := box18909_0_gram59_rightRows.map Grid.ofRows
private theorem box18909_0_gram59_right_eq : splitChild? row18909Orientation.signs box18909_0_gram55_right 0 0 5 9 (85540618340072) true = box18909_0_gram59_right := by decide +kernel

private def box18909_0_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram59_left.bind (run row18909Orientation.signs 27 0x539792532130a19575a1a971321072a5a19521536052a971a25150315397a19575a1a971a195a971a195a971a1957253a971a1957593))).map Grid.toRows)
private def box18909_0_gram60_run0 : Option (Grid 12) := box18909_0_gram60_run0Rows.map Grid.ofRows
private theorem box18909_0_gram60_run0_eq : (box18909_0_gram59_left.bind (run row18909Orientation.signs 27 0x539792532130a19575a1a971321072a5a19521536052a971a25150315397a19575a1a971a195a971a195a971a1957253a971a1957593)) = box18909_0_gram60_run0 := by decide +kernel

private theorem box18909_0_gram60_run : box18909_0_gram59_left.bind (run row18909Orientation.signs 27 0x539792532130a19575a1a971321072a5a19521536052a971a25150315397a19575a1a971a195a971a195a971a1957253a971a1957593) = box18909_0_gram60_run0 :=
  box18909_0_gram60_run0_eq

private def box18909_0_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram60_run0 0 0 1 9 (45538916597564) false).map Grid.toRows)
private def box18909_0_gram60_left : Option (Grid 12) := box18909_0_gram60_leftRows.map Grid.ofRows
private theorem box18909_0_gram60_left_eq : splitChild? row18909Orientation.signs box18909_0_gram60_run0 0 0 1 9 (45538916597564) false = box18909_0_gram60_left := by decide +kernel

private def box18909_0_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram60_run0 0 0 1 9 (45538916597564) true).map Grid.toRows)
private def box18909_0_gram60_right : Option (Grid 12) := box18909_0_gram60_rightRows.map Grid.ofRows
private theorem box18909_0_gram60_right_eq : splitChild? row18909Orientation.signs box18909_0_gram60_run0 0 0 1 9 (45538916597564) true = box18909_0_gram60_right := by decide +kernel

private def box18909_0_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram60_left.bind (run row18909Orientation.signs 32 0x8653637285415431658043808520321086ba85a9a6b8a8b682b672a5b26575639853865321538543814363726532543275a172a1a891a6917691a291405185415431432143802130321086ba54964296927692a57263985364532153637261726052653272a1a891a6917691a291a9714051854154318231503143802130321053976395a19572939853425321536152653275a1a95192514051854154316390213032105397a1952153605275a190a16591a971a951905150312130612032105397a195619421538143a052605275a1659154914391a2917291a971a95192515031213061203210))).map Grid.toRows)
private def box18909_0_gram61_run0 : Option (Grid 12) := box18909_0_gram61_run0Rows.map Grid.ofRows
private theorem box18909_0_gram61_run0_eq : (box18909_0_gram60_left.bind (run row18909Orientation.signs 32 0x8653637285415431658043808520321086ba85a9a6b8a8b682b672a5b26575639853865321538543814363726532543275a172a1a891a6917691a291405185415431432143802130321086ba54964296927692a57263985364532153637261726052653272a1a891a6917691a291a9714051854154318231503143802130321053976395a19572939853425321536152653275a1a95192514051854154316390213032105397a1952153605275a190a16591a971a951905150312130612032105397a195619421538143a052605275a1659154914391a2917291a971a95192515031213061203210)) = box18909_0_gram61_run0 := by decide +kernel

private def box18909_0_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram61_run0.bind (run row18909Orientation.signs 32 0x8653637285415431658043808520321086ba85a9a6b8a8b682b672a5b26575639853865321538543814363726532543275a172a1a891a6917691a291405185415431432143802130321086ba54964296927692a57263985364532153637261726052653272a1a891a6917691a291a9714051854154318231503143802130321053976395a19572939853425321536152653275a1a95192514051854154316390213032105397a195))).map Grid.toRows)
private def box18909_0_gram61_run32 : Option (Grid 12) := box18909_0_gram61_run32Rows.map Grid.ofRows
private theorem box18909_0_gram61_run32_eq : (box18909_0_gram61_run0.bind (run row18909Orientation.signs 32 0x8653637285415431658043808520321086ba85a9a6b8a8b682b672a5b26575639853865321538543814363726532543275a172a1a891a6917691a291405185415431432143802130321086ba54964296927692a57263985364532153637261726052653272a1a891a6917691a291a9714051854154318231503143802130321053976395a19572939853425321536152653275a1a95192514051854154316390213032105397a195)) = box18909_0_gram61_run32 := by decide +kernel

private def box18909_0_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram61_run32.bind (run row18909Orientation.signs 32 0x8653637285415431658043808520321086ba85a9a6b8a8b682b672a5b26575639853865321538543814363726532543275a172a1a891a6917691a291405185415431432143802130321086ba54964296927692a57263985364532153637261726052653272a1a891))).map Grid.toRows)
private def box18909_0_gram61_run64 : Option (Grid 12) := box18909_0_gram61_run64Rows.map Grid.ofRows
private theorem box18909_0_gram61_run64_eq : (box18909_0_gram61_run32.bind (run row18909Orientation.signs 32 0x8653637285415431658043808520321086ba85a9a6b8a8b682b672a5b26575639853865321538543814363726532543275a172a1a891a6917691a291405185415431432143802130321086ba54964296927692a57263985364532153637261726052653272a1a891)) = box18909_0_gram61_run64 := by decide +kernel

private def box18909_0_gram61_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram61_run64.bind (run row18909Orientation.signs 20 0x8653637285415431658043808520321086ba85a9a6b8a8b682b672a5b26575639853865321538543))).map Grid.toRows)
private def box18909_0_gram61_run96 : Option (Grid 12) := box18909_0_gram61_run96Rows.map Grid.ofRows
private theorem box18909_0_gram61_run96_eq : (box18909_0_gram61_run64.bind (run row18909Orientation.signs 20 0x8653637285415431658043808520321086ba85a9a6b8a8b682b672a5b26575639853865321538543)) = box18909_0_gram61_run96 := by decide +kernel

private theorem box18909_0_gram61_run : box18909_0_gram60_left.bind (run row18909Orientation.signs 116 0x8653637285415431658043808520321086ba85a9a6b8a8b682b672a5b26575639853865321538543814363726532543275a172a1a891a6917691a291405185415431432143802130321086ba54964296927692a57263985364532153637261726052653272a1a891a6917691a291a9714051854154318231503143802130321053976395a19572939853425321536152653275a1a95192514051854154316390213032105397a1952153605275a190a16591a971a951905150312130612032105397a195619421538143a052605275a1659154914391a2917291a971a95192515031213061203210) = box18909_0_gram61_run96 :=
  run_from_eq row18909Orientation.signs 32 84 0x8653637285415431658043808520321086ba85a9a6b8a8b682b672a5b26575639853865321538543814363726532543275a172a1a891a6917691a291405185415431432143802130321086ba54964296927692a57263985364532153637261726052653272a1a891a6917691a291a9714051854154318231503143802130321053976395a19572939853425321536152653275a1a95192514051854154316390213032105397a1952153605275a190a16591a971a951905150312130612032105397a195619421538143a052605275a1659154914391a2917291a971a95192515031213061203210 box18909_0_gram61_run0_eq (run_from_eq row18909Orientation.signs 32 52 0x8653637285415431658043808520321086ba85a9a6b8a8b682b672a5b26575639853865321538543814363726532543275a172a1a891a6917691a291405185415431432143802130321086ba54964296927692a57263985364532153637261726052653272a1a891a6917691a291a9714051854154318231503143802130321053976395a19572939853425321536152653275a1a95192514051854154316390213032105397a195 box18909_0_gram61_run32_eq (run_from_eq row18909Orientation.signs 32 20 0x8653637285415431658043808520321086ba85a9a6b8a8b682b672a5b26575639853865321538543814363726532543275a172a1a891a6917691a291405185415431432143802130321086ba54964296927692a57263985364532153637261726052653272a1a891 box18909_0_gram61_run64_eq (box18909_0_gram61_run96_eq)))

def box18909_0_gram61 : Tree 12 := .close 116 0x8653637285415431658043808520321086ba85a9a6b8a8b682b672a5b26575639853865321538543814363726532543275a172a1a891a6917691a291405185415431432143802130321086ba54964296927692a57263985364532153637261726052653272a1a891a6917691a291a9714051854154318231503143802130321053976395a19572939853425321536152653275a1a95192514051854154316390213032105397a1952153605275a190a16591a971a951905150312130612032105397a195619421538143a052605275a1659154914391a2917291a971a95192515031213061203210
private theorem box18909_0_gram61_checked : box18909_0_gram61.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram60_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram61_run (by decide +kernel)

private def box18909_0_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram60_right.bind (run row18909Orientation.signs 20 0x91656194645365323210219663956195619492736453925372536152653272a16390549143919051))).map Grid.toRows)
private def box18909_0_gram62_run0 : Option (Grid 12) := box18909_0_gram62_run0Rows.map Grid.ofRows
private theorem box18909_0_gram62_run0_eq : (box18909_0_gram60_right.bind (run row18909Orientation.signs 20 0x91656194645365323210219663956195619492736453925372536152653272a16390549143919051)) = box18909_0_gram62_run0 := by decide +kernel

private theorem box18909_0_gram62_run : box18909_0_gram60_right.bind (run row18909Orientation.signs 20 0x91656194645365323210219663956195619492736453925372536152653272a16390549143919051) = box18909_0_gram62_run0 :=
  box18909_0_gram62_run0_eq

def box18909_0_gram62 : Tree 12 := .close 20 0x91656194645365323210219663956195619492736453925372536152653272a16390549143919051
private theorem box18909_0_gram62_checked : box18909_0_gram62.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram60_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram62_run (by decide +kernel)

def box18909_0_gram60 : Tree 12 := .split 27 0x539792532130a19575a1a971321072a5a19521536052a971a25150315397a19575a1a971a195a971a195a971a1957253a971a1957593 1 9 (45538916597564) box18909_0_gram61 box18909_0_gram62
private theorem box18909_0_gram60_checked : box18909_0_gram60.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram59_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram60_run box18909_0_gram60_left_eq box18909_0_gram60_right_eq box18909_0_gram61_checked box18909_0_gram62_checked

private def box18909_0_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram59_right.bind (run row18909Orientation.signs 26 0x312032a5a2717293729192739253725372a1a231a397539772a5a195759375a1a971a951a231a397a195a971a951a195a971a195))).map Grid.toRows)
private def box18909_0_gram63_run0 : Option (Grid 12) := box18909_0_gram63_run0Rows.map Grid.ofRows
private theorem box18909_0_gram63_run0_eq : (box18909_0_gram59_right.bind (run row18909Orientation.signs 26 0x312032a5a2717293729192739253725372a1a231a397539772a5a195759375a1a971a951a231a397a195a971a951a195a971a195)) = box18909_0_gram63_run0 := by decide +kernel

private theorem box18909_0_gram63_run : box18909_0_gram59_right.bind (run row18909Orientation.signs 26 0x312032a5a2717293729192739253725372a1a231a397539772a5a195759375a1a971a951a231a397a195a971a951a195a971a195) = box18909_0_gram63_run0 :=
  box18909_0_gram63_run0_eq

def box18909_0_gram63 : Tree 12 := .close 26 0x312032a5a2717293729192739253725372a1a231a397539772a5a195759375a1a971a951a231a397a195a971a951a195a971a195
private theorem box18909_0_gram63_checked : box18909_0_gram63.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram59_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram63_run (by decide +kernel)

def box18909_0_gram59 : Tree 12 := .split 0 0x0 5 9 (85540618340072) box18909_0_gram60 box18909_0_gram63
private theorem box18909_0_gram59_checked : box18909_0_gram59.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram55_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram59_run box18909_0_gram59_left_eq box18909_0_gram59_right_eq box18909_0_gram60_checked box18909_0_gram63_checked

def box18909_0_gram55 : Tree 12 := .split 0 0x0 3 9 (-156520458802562) box18909_0_gram56 box18909_0_gram59
private theorem box18909_0_gram55_checked : box18909_0_gram55.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram54_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram55_run box18909_0_gram55_left_eq box18909_0_gram55_right_eq box18909_0_gram56_checked box18909_0_gram59_checked

private def box18909_0_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram54_right.bind (run row18909Orientation.signs 6 0xa397a1959153a97193519531))).map Grid.toRows)
private def box18909_0_gram64_run0 : Option (Grid 12) := box18909_0_gram64_run0Rows.map Grid.ofRows
private theorem box18909_0_gram64_run0_eq : (box18909_0_gram54_right.bind (run row18909Orientation.signs 6 0xa397a1959153a97193519531)) = box18909_0_gram64_run0 := by decide +kernel

private theorem box18909_0_gram64_run : box18909_0_gram54_right.bind (run row18909Orientation.signs 6 0xa397a1959153a97193519531) = box18909_0_gram64_run0 :=
  box18909_0_gram64_run0_eq

private def box18909_0_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram64_run0 0 0 1 9 (105058233890530) false).map Grid.toRows)
private def box18909_0_gram64_left : Option (Grid 12) := box18909_0_gram64_leftRows.map Grid.ofRows
private theorem box18909_0_gram64_left_eq : splitChild? row18909Orientation.signs box18909_0_gram64_run0 0 0 1 9 (105058233890530) false = box18909_0_gram64_left := by decide +kernel

private def box18909_0_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram64_run0 0 0 1 9 (105058233890530) true).map Grid.toRows)
private def box18909_0_gram64_right : Option (Grid 12) := box18909_0_gram64_rightRows.map Grid.ofRows
private theorem box18909_0_gram64_right_eq : splitChild? row18909Orientation.signs box18909_0_gram64_run0 0 0 1 9 (105058233890530) true = box18909_0_gram64_right := by decide +kernel

private def box18909_0_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram64_left.bind (run row18909Orientation.signs 7 0x312032a5a231a195a971a195a971))).map Grid.toRows)
private def box18909_0_gram65_run0 : Option (Grid 12) := box18909_0_gram65_run0Rows.map Grid.ofRows
private theorem box18909_0_gram65_run0_eq : (box18909_0_gram64_left.bind (run row18909Orientation.signs 7 0x312032a5a231a195a971a195a971)) = box18909_0_gram65_run0 := by decide +kernel

private theorem box18909_0_gram65_run : box18909_0_gram64_left.bind (run row18909Orientation.signs 7 0x312032a5a231a195a971a195a971) = box18909_0_gram65_run0 :=
  box18909_0_gram65_run0_eq

def box18909_0_gram65 : Tree 12 := .close 7 0x312032a5a231a195a971a195a971
private theorem box18909_0_gram65_checked : box18909_0_gram65.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram64_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram65_run (by decide +kernel)

private def box18909_0_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram64_right.bind (run row18909Orientation.signs 1 0x9031))).map Grid.toRows)
private def box18909_0_gram66_run0 : Option (Grid 12) := box18909_0_gram66_run0Rows.map Grid.ofRows
private theorem box18909_0_gram66_run0_eq : (box18909_0_gram64_right.bind (run row18909Orientation.signs 1 0x9031)) = box18909_0_gram66_run0 := by decide +kernel

private theorem box18909_0_gram66_run : box18909_0_gram64_right.bind (run row18909Orientation.signs 1 0x9031) = box18909_0_gram66_run0 :=
  box18909_0_gram66_run0_eq

def box18909_0_gram66 : Tree 12 := .close 1 0x9031
private theorem box18909_0_gram66_checked : box18909_0_gram66.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram64_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram66_run (by decide +kernel)

def box18909_0_gram64 : Tree 12 := .split 6 0xa397a1959153a97193519531 1 9 (105058233890530) box18909_0_gram65 box18909_0_gram66
private theorem box18909_0_gram64_checked : box18909_0_gram64.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram54_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram64_run box18909_0_gram64_left_eq box18909_0_gram64_right_eq box18909_0_gram65_checked box18909_0_gram66_checked

def box18909_0_gram54 : Tree 12 := .split 0 0x0 1 9 (77467955121219) box18909_0_gram55 box18909_0_gram64
private theorem box18909_0_gram54_checked : box18909_0_gram54.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram53_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram54_run box18909_0_gram54_left_eq box18909_0_gram54_right_eq box18909_0_gram55_checked box18909_0_gram64_checked

private theorem box18909_0_gram67_run : box18909_0_gram53_right.bind (run row18909Orientation.signs 0 0x0) = box18909_0_gram53_right :=
  run_from_zero row18909Orientation.signs 0 box18909_0_gram53_right

private def box18909_0_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram53_right 0 0 1 9 (71843068195905) false).map Grid.toRows)
private def box18909_0_gram67_left : Option (Grid 12) := box18909_0_gram67_leftRows.map Grid.ofRows
private theorem box18909_0_gram67_left_eq : splitChild? row18909Orientation.signs box18909_0_gram53_right 0 0 1 9 (71843068195905) false = box18909_0_gram67_left := by decide +kernel

private def box18909_0_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram53_right 0 0 1 9 (71843068195905) true).map Grid.toRows)
private def box18909_0_gram67_right : Option (Grid 12) := box18909_0_gram67_rightRows.map Grid.ofRows
private theorem box18909_0_gram67_right_eq : splitChild? row18909Orientation.signs box18909_0_gram53_right 0 0 1 9 (71843068195905) true = box18909_0_gram67_right := by decide +kernel

private def box18909_0_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram67_left.bind (run row18909Orientation.signs 7 0x91a5a192a132a253a397a9519251))).map Grid.toRows)
private def box18909_0_gram68_run0 : Option (Grid 12) := box18909_0_gram68_run0Rows.map Grid.ofRows
private theorem box18909_0_gram68_run0_eq : (box18909_0_gram67_left.bind (run row18909Orientation.signs 7 0x91a5a192a132a253a397a9519251)) = box18909_0_gram68_run0 := by decide +kernel

private theorem box18909_0_gram68_run : box18909_0_gram67_left.bind (run row18909Orientation.signs 7 0x91a5a192a132a253a397a9519251) = box18909_0_gram68_run0 :=
  box18909_0_gram68_run0_eq

def box18909_0_gram68 : Tree 12 := .close 7 0x91a5a192a132a253a397a9519251
private theorem box18909_0_gram68_checked : box18909_0_gram68.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram67_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram68_run (by decide +kernel)

private def box18909_0_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram67_right.bind (run row18909Orientation.signs 1 0xa971))).map Grid.toRows)
private def box18909_0_gram69_run0 : Option (Grid 12) := box18909_0_gram69_run0Rows.map Grid.ofRows
private theorem box18909_0_gram69_run0_eq : (box18909_0_gram67_right.bind (run row18909Orientation.signs 1 0xa971)) = box18909_0_gram69_run0 := by decide +kernel

private theorem box18909_0_gram69_run : box18909_0_gram67_right.bind (run row18909Orientation.signs 1 0xa971) = box18909_0_gram69_run0 :=
  box18909_0_gram69_run0_eq

private def box18909_0_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram69_run0 0 0 3 9 (-148687631816088) false).map Grid.toRows)
private def box18909_0_gram69_left : Option (Grid 12) := box18909_0_gram69_leftRows.map Grid.ofRows
private theorem box18909_0_gram69_left_eq : splitChild? row18909Orientation.signs box18909_0_gram69_run0 0 0 3 9 (-148687631816088) false = box18909_0_gram69_left := by decide +kernel

private def box18909_0_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram69_run0 0 0 3 9 (-148687631816088) true).map Grid.toRows)
private def box18909_0_gram69_right : Option (Grid 12) := box18909_0_gram69_rightRows.map Grid.ofRows
private theorem box18909_0_gram69_right_eq : splitChild? row18909Orientation.signs box18909_0_gram69_run0 0 0 3 9 (-148687631816088) true = box18909_0_gram69_right := by decide +kernel

private def box18909_0_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram69_left.bind (run row18909Orientation.signs 1 0x9031))).map Grid.toRows)
private def box18909_0_gram70_run0 : Option (Grid 12) := box18909_0_gram70_run0Rows.map Grid.ofRows
private theorem box18909_0_gram70_run0_eq : (box18909_0_gram69_left.bind (run row18909Orientation.signs 1 0x9031)) = box18909_0_gram70_run0 := by decide +kernel

private theorem box18909_0_gram70_run : box18909_0_gram69_left.bind (run row18909Orientation.signs 1 0x9031) = box18909_0_gram70_run0 :=
  box18909_0_gram70_run0_eq

def box18909_0_gram70 : Tree 12 := .close 1 0x9031
private theorem box18909_0_gram70_checked : box18909_0_gram70.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram69_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram70_run (by decide +kernel)

private def box18909_0_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram69_right.bind (run row18909Orientation.signs 3 0x9132a3979253))).map Grid.toRows)
private def box18909_0_gram71_run0 : Option (Grid 12) := box18909_0_gram71_run0Rows.map Grid.ofRows
private theorem box18909_0_gram71_run0_eq : (box18909_0_gram69_right.bind (run row18909Orientation.signs 3 0x9132a3979253)) = box18909_0_gram71_run0 := by decide +kernel

private theorem box18909_0_gram71_run : box18909_0_gram69_right.bind (run row18909Orientation.signs 3 0x9132a3979253) = box18909_0_gram71_run0 :=
  box18909_0_gram71_run0_eq

private def box18909_0_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram71_run0 0 0 5 9 (159788545037860) false).map Grid.toRows)
private def box18909_0_gram71_left : Option (Grid 12) := box18909_0_gram71_leftRows.map Grid.ofRows
private theorem box18909_0_gram71_left_eq : splitChild? row18909Orientation.signs box18909_0_gram71_run0 0 0 5 9 (159788545037860) false = box18909_0_gram71_left := by decide +kernel

private def box18909_0_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram71_run0 0 0 5 9 (159788545037860) true).map Grid.toRows)
private def box18909_0_gram71_right : Option (Grid 12) := box18909_0_gram71_rightRows.map Grid.ofRows
private theorem box18909_0_gram71_right_eq : splitChild? row18909Orientation.signs box18909_0_gram71_run0 0 0 5 9 (159788545037860) true = box18909_0_gram71_right := by decide +kernel

private def box18909_0_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram71_left.bind (run row18909Orientation.signs 29 0x312032a5a293a973a352a293a973a352a231a195a973a352a231a397a195a971a951a195a971a195a293a971a195a971a195a971a195a971a195))).map Grid.toRows)
private def box18909_0_gram72_run0 : Option (Grid 12) := box18909_0_gram72_run0Rows.map Grid.ofRows
private theorem box18909_0_gram72_run0_eq : (box18909_0_gram71_left.bind (run row18909Orientation.signs 29 0x312032a5a293a973a352a293a973a352a231a195a973a352a231a397a195a971a951a195a971a195a293a971a195a971a195a971a195a971a195)) = box18909_0_gram72_run0 := by decide +kernel

private theorem box18909_0_gram72_run : box18909_0_gram71_left.bind (run row18909Orientation.signs 29 0x312032a5a293a973a352a293a973a352a231a195a973a352a231a397a195a971a951a195a971a195a293a971a195a971a195a971a195a971a195) = box18909_0_gram72_run0 :=
  box18909_0_gram72_run0_eq

def box18909_0_gram72 : Tree 12 := .close 29 0x312032a5a293a973a352a293a973a352a231a195a973a352a231a397a195a971a951a195a971a195a293a971a195a971a195a971a195a971a195
private theorem box18909_0_gram72_checked : box18909_0_gram72.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram71_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram72_run (by decide +kernel)

private def box18909_0_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram71_right.bind (run row18909Orientation.signs 8 0xa293a973a253a352a397a2939253a951))).map Grid.toRows)
private def box18909_0_gram73_run0 : Option (Grid 12) := box18909_0_gram73_run0Rows.map Grid.ofRows
private theorem box18909_0_gram73_run0_eq : (box18909_0_gram71_right.bind (run row18909Orientation.signs 8 0xa293a973a253a352a397a2939253a951)) = box18909_0_gram73_run0 := by decide +kernel

private theorem box18909_0_gram73_run : box18909_0_gram71_right.bind (run row18909Orientation.signs 8 0xa293a973a253a352a397a2939253a951) = box18909_0_gram73_run0 :=
  box18909_0_gram73_run0_eq

def box18909_0_gram73 : Tree 12 := .close 8 0xa293a973a253a352a397a2939253a951
private theorem box18909_0_gram73_checked : box18909_0_gram73.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram71_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram73_run (by decide +kernel)

def box18909_0_gram71 : Tree 12 := .split 3 0x9132a3979253 5 9 (159788545037860) box18909_0_gram72 box18909_0_gram73
private theorem box18909_0_gram71_checked : box18909_0_gram71.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram69_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram71_run box18909_0_gram71_left_eq box18909_0_gram71_right_eq box18909_0_gram72_checked box18909_0_gram73_checked

def box18909_0_gram69 : Tree 12 := .split 1 0xa971 3 9 (-148687631816088) box18909_0_gram70 box18909_0_gram71
private theorem box18909_0_gram69_checked : box18909_0_gram69.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram67_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram69_run box18909_0_gram69_left_eq box18909_0_gram69_right_eq box18909_0_gram70_checked box18909_0_gram71_checked

def box18909_0_gram67 : Tree 12 := .split 0 0x0 1 9 (71843068195905) box18909_0_gram68 box18909_0_gram69
private theorem box18909_0_gram67_checked : box18909_0_gram67.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram53_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram67_run box18909_0_gram67_left_eq box18909_0_gram67_right_eq box18909_0_gram68_checked box18909_0_gram69_checked

def box18909_0_gram53 : Tree 12 := .split 1 0x6397 5 9 (124292131617894) box18909_0_gram54 box18909_0_gram67
theorem box18909_0_gram53_checked : box18909_0_gram53.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram52_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram53_run box18909_0_gram53_left_eq box18909_0_gram53_right_eq box18909_0_gram54_checked box18909_0_gram67_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
