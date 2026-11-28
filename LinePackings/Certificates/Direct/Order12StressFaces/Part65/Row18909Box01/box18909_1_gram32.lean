module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box01.Bounds

/-! # Gram checks for row 18909 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_1_gram32_run : box18909_1_gram20_right.bind (run row18909Orientation.signs 0 0x0) = box18909_1_gram20_right :=
  run_from_zero row18909Orientation.signs 0 box18909_1_gram20_right

private def box18909_1_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram20_right 0 0 3 9 (-55239821016517) false).map Grid.toRows)
private def box18909_1_gram32_left : Option (Grid 12) := box18909_1_gram32_leftRows.map Grid.ofRows
private theorem box18909_1_gram32_left_eq : splitChild? row18909Orientation.signs box18909_1_gram20_right 0 0 3 9 (-55239821016517) false = box18909_1_gram32_left := by decide +kernel

private def box18909_1_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram20_right 0 0 3 9 (-55239821016517) true).map Grid.toRows)
private def box18909_1_gram32_right : Option (Grid 12) := box18909_1_gram32_rightRows.map Grid.ofRows
private theorem box18909_1_gram32_right_eq : splitChild? row18909Orientation.signs box18909_1_gram20_right 0 0 3 9 (-55239821016517) true = box18909_1_gram32_right := by decide +kernel

private def box18909_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram32_left.bind (run row18909Orientation.signs 2 0x63979253))).map Grid.toRows)
private def box18909_1_gram33_run0 : Option (Grid 12) := box18909_1_gram33_run0Rows.map Grid.ofRows
private theorem box18909_1_gram33_run0_eq : (box18909_1_gram32_left.bind (run row18909Orientation.signs 2 0x63979253)) = box18909_1_gram33_run0 := by decide +kernel

private theorem box18909_1_gram33_run : box18909_1_gram32_left.bind (run row18909Orientation.signs 2 0x63979253) = box18909_1_gram33_run0 :=
  box18909_1_gram33_run0_eq

private def box18909_1_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram33_run0 0 0 1 9 (46793312921539) false).map Grid.toRows)
private def box18909_1_gram33_left : Option (Grid 12) := box18909_1_gram33_leftRows.map Grid.ofRows
private theorem box18909_1_gram33_left_eq : splitChild? row18909Orientation.signs box18909_1_gram33_run0 0 0 1 9 (46793312921539) false = box18909_1_gram33_left := by decide +kernel

private def box18909_1_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram33_run0 0 0 1 9 (46793312921539) true).map Grid.toRows)
private def box18909_1_gram33_right : Option (Grid 12) := box18909_1_gram33_rightRows.map Grid.ofRows
private theorem box18909_1_gram33_right_eq : splitChild? row18909Orientation.signs box18909_1_gram33_run0 0 0 1 9 (46793312921539) true = box18909_1_gram33_right := by decide +kernel

private def box18909_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram33_left.bind (run row18909Orientation.signs 7 0x7291a971a1756194725375917491))).map Grid.toRows)
private def box18909_1_gram34_run0 : Option (Grid 12) := box18909_1_gram34_run0Rows.map Grid.ofRows
private theorem box18909_1_gram34_run0_eq : (box18909_1_gram33_left.bind (run row18909Orientation.signs 7 0x7291a971a1756194725375917491)) = box18909_1_gram34_run0 := by decide +kernel

private theorem box18909_1_gram34_run : box18909_1_gram33_left.bind (run row18909Orientation.signs 7 0x7291a971a1756194725375917491) = box18909_1_gram34_run0 :=
  box18909_1_gram34_run0_eq

private def box18909_1_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram34_run0 0 0 5 9 (21715933723102) false).map Grid.toRows)
private def box18909_1_gram34_left : Option (Grid 12) := box18909_1_gram34_leftRows.map Grid.ofRows
private theorem box18909_1_gram34_left_eq : splitChild? row18909Orientation.signs box18909_1_gram34_run0 0 0 5 9 (21715933723102) false = box18909_1_gram34_left := by decide +kernel

private def box18909_1_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram34_run0 0 0 5 9 (21715933723102) true).map Grid.toRows)
private def box18909_1_gram34_right : Option (Grid 12) := box18909_1_gram34_rightRows.map Grid.ofRows
private theorem box18909_1_gram34_right_eq : splitChild? row18909Orientation.signs box18909_1_gram34_run0 0 0 5 9 (21715933723102) true = box18909_1_gram34_right := by decide +kernel

private def box18909_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram34_left.bind (run row18909Orientation.signs 2 0x54919051))).map Grid.toRows)
private def box18909_1_gram35_run0 : Option (Grid 12) := box18909_1_gram35_run0Rows.map Grid.ofRows
private theorem box18909_1_gram35_run0_eq : (box18909_1_gram34_left.bind (run row18909Orientation.signs 2 0x54919051)) = box18909_1_gram35_run0 := by decide +kernel

private theorem box18909_1_gram35_run : box18909_1_gram34_left.bind (run row18909Orientation.signs 2 0x54919051) = box18909_1_gram35_run0 :=
  box18909_1_gram35_run0_eq

private def box18909_1_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram35_run0 0 0 3 9 (-75519364409955) false).map Grid.toRows)
private def box18909_1_gram35_left : Option (Grid 12) := box18909_1_gram35_leftRows.map Grid.ofRows
private theorem box18909_1_gram35_left_eq : splitChild? row18909Orientation.signs box18909_1_gram35_run0 0 0 3 9 (-75519364409955) false = box18909_1_gram35_left := by decide +kernel

private def box18909_1_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram35_run0 0 0 3 9 (-75519364409955) true).map Grid.toRows)
private def box18909_1_gram35_right : Option (Grid 12) := box18909_1_gram35_rightRows.map Grid.ofRows
private theorem box18909_1_gram35_right_eq : splitChild? row18909Orientation.signs box18909_1_gram35_run0 0 0 3 9 (-75519364409955) true = box18909_1_gram35_right := by decide +kernel

private def box18909_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram35_left.bind (run row18909Orientation.signs 32 0x816386538543814343215496429664956395619592636453653221303210219663926372617276917693639061207296605285415031213032106397729371939253215353914391))).map Grid.toRows)
private def box18909_1_gram36_run0 : Option (Grid 12) := box18909_1_gram36_run0Rows.map Grid.ofRows
private theorem box18909_1_gram36_run0_eq : (box18909_1_gram35_left.bind (run row18909Orientation.signs 32 0x816386538543814343215496429664956395619592636453653221303210219663926372617276917693639061207296605285415031213032106397729371939253215353914391)) = box18909_1_gram36_run0 := by decide +kernel

private def box18909_1_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram36_run0.bind (run row18909Orientation.signs 4 0x8163865385438143))).map Grid.toRows)
private def box18909_1_gram36_run32 : Option (Grid 12) := box18909_1_gram36_run32Rows.map Grid.ofRows
private theorem box18909_1_gram36_run32_eq : (box18909_1_gram36_run0.bind (run row18909Orientation.signs 4 0x8163865385438143)) = box18909_1_gram36_run32 := by decide +kernel

private theorem box18909_1_gram36_run : box18909_1_gram35_left.bind (run row18909Orientation.signs 36 0x816386538543814343215496429664956395619592636453653221303210219663926372617276917693639061207296605285415031213032106397729371939253215353914391) = box18909_1_gram36_run32 :=
  run_from_eq row18909Orientation.signs 32 4 0x816386538543814343215496429664956395619592636453653221303210219663926372617276917693639061207296605285415031213032106397729371939253215353914391 box18909_1_gram36_run0_eq (box18909_1_gram36_run32_eq)

def box18909_1_gram36 : Tree 12 := .close 36 0x816386538543814343215496429664956395619592636453653221303210219663926372617276917693639061207296605285415031213032106397729371939253215353914391
private theorem box18909_1_gram36_checked : box18909_1_gram36.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram35_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram36_run (by decide +kernel)

private def box18909_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram35_right.bind (run row18909Orientation.signs 32 0x6183814361724321213032107296429621966495639543957293925361726532769165916491213032102196617276912130321021967293617276913210729676937293619392532153639263902130321021536092925353919031))).map Grid.toRows)
private def box18909_1_gram37_run0 : Option (Grid 12) := box18909_1_gram37_run0Rows.map Grid.ofRows
private theorem box18909_1_gram37_run0_eq : (box18909_1_gram35_right.bind (run row18909Orientation.signs 32 0x6183814361724321213032107296429621966495639543957293925361726532769165916491213032102196617276912130321021967293617276913210729676937293619392532153639263902130321021536092925353919031)) = box18909_1_gram37_run0 := by decide +kernel

private def box18909_1_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram37_run0.bind (run row18909Orientation.signs 14 0x61838143617243212130321072964296219664956395439572939253))).map Grid.toRows)
private def box18909_1_gram37_run32 : Option (Grid 12) := box18909_1_gram37_run32Rows.map Grid.ofRows
private theorem box18909_1_gram37_run32_eq : (box18909_1_gram37_run0.bind (run row18909Orientation.signs 14 0x61838143617243212130321072964296219664956395439572939253)) = box18909_1_gram37_run32 := by decide +kernel

private theorem box18909_1_gram37_run : box18909_1_gram35_right.bind (run row18909Orientation.signs 46 0x6183814361724321213032107296429621966495639543957293925361726532769165916491213032102196617276912130321021967293617276913210729676937293619392532153639263902130321021536092925353919031) = box18909_1_gram37_run32 :=
  run_from_eq row18909Orientation.signs 32 14 0x6183814361724321213032107296429621966495639543957293925361726532769165916491213032102196617276912130321021967293617276913210729676937293619392532153639263902130321021536092925353919031 box18909_1_gram37_run0_eq (box18909_1_gram37_run32_eq)

def box18909_1_gram37 : Tree 12 := .close 46 0x6183814361724321213032107296429621966495639543957293925361726532769165916491213032102196617276912130321021967293617276913210729676937293619392532153639263902130321021536092925353919031
private theorem box18909_1_gram37_checked : box18909_1_gram37.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram35_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram37_run (by decide +kernel)

def box18909_1_gram35 : Tree 12 := .split 2 0x54919051 3 9 (-75519364409955) box18909_1_gram36 box18909_1_gram37
private theorem box18909_1_gram35_checked : box18909_1_gram35.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram34_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram35_run box18909_1_gram35_left_eq box18909_1_gram35_right_eq box18909_1_gram36_checked box18909_1_gram37_checked

private def box18909_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram34_right.bind (run row18909Orientation.signs 29 0xa195a491a971a195a971a195215376a1a691a971213061203210a1956052a971502121303210a195a971a1952153a9713210a195215354915391))).map Grid.toRows)
private def box18909_1_gram38_run0 : Option (Grid 12) := box18909_1_gram38_run0Rows.map Grid.ofRows
private theorem box18909_1_gram38_run0_eq : (box18909_1_gram34_right.bind (run row18909Orientation.signs 29 0xa195a491a971a195a971a195215376a1a691a971213061203210a1956052a971502121303210a195a971a1952153a9713210a195215354915391)) = box18909_1_gram38_run0 := by decide +kernel

private theorem box18909_1_gram38_run : box18909_1_gram34_right.bind (run row18909Orientation.signs 29 0xa195a491a971a195a971a195215376a1a691a971213061203210a1956052a971502121303210a195a971a1952153a9713210a195215354915391) = box18909_1_gram38_run0 :=
  box18909_1_gram38_run0_eq

private def box18909_1_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram38_run0 0 0 3 9 (-75519364409955) false).map Grid.toRows)
private def box18909_1_gram38_left : Option (Grid 12) := box18909_1_gram38_leftRows.map Grid.ofRows
private theorem box18909_1_gram38_left_eq : splitChild? row18909Orientation.signs box18909_1_gram38_run0 0 0 3 9 (-75519364409955) false = box18909_1_gram38_left := by decide +kernel

private def box18909_1_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram38_run0 0 0 3 9 (-75519364409955) true).map Grid.toRows)
private def box18909_1_gram38_right : Option (Grid 12) := box18909_1_gram38_rightRows.map Grid.ofRows
private theorem box18909_1_gram38_right_eq : splitChild? row18909Orientation.signs box18909_1_gram38_run0 0 0 3 9 (-75519364409955) true = box18909_1_gram38_right := by decide +kernel

private def box18909_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram38_left.bind (run row18909Orientation.signs 32 0x864086baa6b8a8b664958653854365326032a691a971a6714051854160314321a84021303210549642962196a4956395a1956195926364539253a0526532321021966395619561526532a9716390639792a57193925381434391a2519031))).map Grid.toRows)
private def box18909_1_gram39_run0 : Option (Grid 12) := box18909_1_gram39_run0Rows.map Grid.ofRows
private theorem box18909_1_gram39_run0_eq : (box18909_1_gram38_left.bind (run row18909Orientation.signs 32 0x864086baa6b8a8b664958653854365326032a691a971a6714051854160314321a84021303210549642962196a4956395a1956195926364539253a0526532321021966395619561526532a9716390639792a57193925381434391a2519031)) = box18909_1_gram39_run0 := by decide +kernel

private def box18909_1_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram39_run0.bind (run row18909Orientation.signs 15 0x864086baa6b8a8b664958653854365326032a691a971a671405185416031))).map Grid.toRows)
private def box18909_1_gram39_run32 : Option (Grid 12) := box18909_1_gram39_run32Rows.map Grid.ofRows
private theorem box18909_1_gram39_run32_eq : (box18909_1_gram39_run0.bind (run row18909Orientation.signs 15 0x864086baa6b8a8b664958653854365326032a691a971a671405185416031)) = box18909_1_gram39_run32 := by decide +kernel

private theorem box18909_1_gram39_run : box18909_1_gram38_left.bind (run row18909Orientation.signs 47 0x864086baa6b8a8b664958653854365326032a691a971a6714051854160314321a84021303210549642962196a4956395a1956195926364539253a0526532321021966395619561526532a9716390639792a57193925381434391a2519031) = box18909_1_gram39_run32 :=
  run_from_eq row18909Orientation.signs 32 15 0x864086baa6b8a8b664958653854365326032a691a971a6714051854160314321a84021303210549642962196a4956395a1956195926364539253a0526532321021966395619561526532a9716390639792a57193925381434391a2519031 box18909_1_gram39_run0_eq (box18909_1_gram39_run32_eq)

def box18909_1_gram39 : Tree 12 := .close 47 0x864086baa6b8a8b664958653854365326032a691a971a6714051854160314321a84021303210549642962196a4956395a1956195926364539253a0526532321021966395619561526532a9716390639792a57193925381434391a2519031
private theorem box18909_1_gram39_checked : box18909_1_gram39.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram38_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram39_run (by decide +kernel)

private def box18909_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram38_right.bind (run row18909Orientation.signs 32 0x98539862853285419831863192318231542153212130321086ba82b65496b29642962196b2a564958673b5639253814365326432a6917691a671a25192314321a8402130321042962196639587a3925364726172a352a05265327691a251923142315021a84082302130321072964296219664937293a0739253639261926372617276914051923150315021213032107296a495a39570939253215353917291a971903121303210))).map Grid.toRows)
private def box18909_1_gram40_run0 : Option (Grid 12) := box18909_1_gram40_run0Rows.map Grid.ofRows
private theorem box18909_1_gram40_run0_eq : (box18909_1_gram38_right.bind (run row18909Orientation.signs 32 0x98539862853285419831863192318231542153212130321086ba82b65496b29642962196b2a564958673b5639253814365326432a6917691a671a25192314321a8402130321042962196639587a3925364726172a352a05265327691a251923142315021a84082302130321072964296219664937293a0739253639261926372617276914051923150315021213032107296a495a39570939253215353917291a971903121303210)) = box18909_1_gram40_run0 := by decide +kernel

private def box18909_1_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram40_run0.bind (run row18909Orientation.signs 32 0x98539862853285419831863192318231542153212130321086ba82b65496b29642962196b2a564958673b5639253814365326432a6917691a671a25192314321a8402130321042962196639587a3925364726172a352a05265327691a251923142315021a8408230))).map Grid.toRows)
private def box18909_1_gram40_run32 : Option (Grid 12) := box18909_1_gram40_run32Rows.map Grid.ofRows
private theorem box18909_1_gram40_run32_eq : (box18909_1_gram40_run0.bind (run row18909Orientation.signs 32 0x98539862853285419831863192318231542153212130321086ba82b65496b29642962196b2a564958673b5639253814365326432a6917691a671a25192314321a8402130321042962196639587a3925364726172a352a05265327691a251923142315021a8408230)) = box18909_1_gram40_run32 := by decide +kernel

private def box18909_1_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram40_run32.bind (run row18909Orientation.signs 20 0x98539862853285419831863192318231542153212130321086ba82b65496b29642962196b2a56495))).map Grid.toRows)
private def box18909_1_gram40_run64 : Option (Grid 12) := box18909_1_gram40_run64Rows.map Grid.ofRows
private theorem box18909_1_gram40_run64_eq : (box18909_1_gram40_run32.bind (run row18909Orientation.signs 20 0x98539862853285419831863192318231542153212130321086ba82b65496b29642962196b2a56495)) = box18909_1_gram40_run64 := by decide +kernel

private theorem box18909_1_gram40_run : box18909_1_gram38_right.bind (run row18909Orientation.signs 84 0x98539862853285419831863192318231542153212130321086ba82b65496b29642962196b2a564958673b5639253814365326432a6917691a671a25192314321a8402130321042962196639587a3925364726172a352a05265327691a251923142315021a84082302130321072964296219664937293a0739253639261926372617276914051923150315021213032107296a495a39570939253215353917291a971903121303210) = box18909_1_gram40_run64 :=
  run_from_eq row18909Orientation.signs 32 52 0x98539862853285419831863192318231542153212130321086ba82b65496b29642962196b2a564958673b5639253814365326432a6917691a671a25192314321a8402130321042962196639587a3925364726172a352a05265327691a251923142315021a84082302130321072964296219664937293a0739253639261926372617276914051923150315021213032107296a495a39570939253215353917291a971903121303210 box18909_1_gram40_run0_eq (run_from_eq row18909Orientation.signs 32 20 0x98539862853285419831863192318231542153212130321086ba82b65496b29642962196b2a564958673b5639253814365326432a6917691a671a25192314321a8402130321042962196639587a3925364726172a352a05265327691a251923142315021a8408230 box18909_1_gram40_run32_eq (box18909_1_gram40_run64_eq))

def box18909_1_gram40 : Tree 12 := .close 84 0x98539862853285419831863192318231542153212130321086ba82b65496b29642962196b2a564958673b5639253814365326432a6917691a671a25192314321a8402130321042962196639587a3925364726172a352a05265327691a251923142315021a84082302130321072964296219664937293a0739253639261926372617276914051923150315021213032107296a495a39570939253215353917291a971903121303210
private theorem box18909_1_gram40_checked : box18909_1_gram40.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram38_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram40_run (by decide +kernel)

def box18909_1_gram38 : Tree 12 := .split 29 0xa195a491a971a195a971a195215376a1a691a971213061203210a1956052a971502121303210a195a971a1952153a9713210a195215354915391 3 9 (-75519364409955) box18909_1_gram39 box18909_1_gram40
private theorem box18909_1_gram38_checked : box18909_1_gram38.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram34_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram38_run box18909_1_gram38_left_eq box18909_1_gram38_right_eq box18909_1_gram39_checked box18909_1_gram40_checked

def box18909_1_gram34 : Tree 12 := .split 7 0x7291a971a1756194725375917491 5 9 (21715933723102) box18909_1_gram35 box18909_1_gram38
private theorem box18909_1_gram34_checked : box18909_1_gram34.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram33_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram34_run box18909_1_gram34_left_eq box18909_1_gram34_right_eq box18909_1_gram35_checked box18909_1_gram38_checked

private def box18909_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram33_right.bind (run row18909Orientation.signs 2 0x43515491))).map Grid.toRows)
private def box18909_1_gram41_run0 : Option (Grid 12) := box18909_1_gram41_run0Rows.map Grid.ofRows
private theorem box18909_1_gram41_run0_eq : (box18909_1_gram33_right.bind (run row18909Orientation.signs 2 0x43515491)) = box18909_1_gram41_run0 := by decide +kernel

private theorem box18909_1_gram41_run : box18909_1_gram33_right.bind (run row18909Orientation.signs 2 0x43515491) = box18909_1_gram41_run0 :=
  box18909_1_gram41_run0_eq

private def box18909_1_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram41_run0 0 0 5 9 (21715933723102) false).map Grid.toRows)
private def box18909_1_gram41_left : Option (Grid 12) := box18909_1_gram41_leftRows.map Grid.ofRows
private theorem box18909_1_gram41_left_eq : splitChild? row18909Orientation.signs box18909_1_gram41_run0 0 0 5 9 (21715933723102) false = box18909_1_gram41_left := by decide +kernel

private def box18909_1_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram41_run0 0 0 5 9 (21715933723102) true).map Grid.toRows)
private def box18909_1_gram41_right : Option (Grid 12) := box18909_1_gram41_rightRows.map Grid.ofRows
private theorem box18909_1_gram41_right_eq : splitChild? row18909Orientation.signs box18909_1_gram41_run0 0 0 5 9 (21715933723102) true = box18909_1_gram41_right := by decide +kernel

private def box18909_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram41_left.bind (run row18909Orientation.signs 6 0x215360929051503192535391))).map Grid.toRows)
private def box18909_1_gram42_run0 : Option (Grid 12) := box18909_1_gram42_run0Rows.map Grid.ofRows
private theorem box18909_1_gram42_run0_eq : (box18909_1_gram41_left.bind (run row18909Orientation.signs 6 0x215360929051503192535391)) = box18909_1_gram42_run0 := by decide +kernel

private theorem box18909_1_gram42_run : box18909_1_gram41_left.bind (run row18909Orientation.signs 6 0x215360929051503192535391) = box18909_1_gram42_run0 :=
  box18909_1_gram42_run0_eq

private def box18909_1_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram42_run0 0 0 3 9 (-75519364409955) false).map Grid.toRows)
private def box18909_1_gram42_left : Option (Grid 12) := box18909_1_gram42_leftRows.map Grid.ofRows
private theorem box18909_1_gram42_left_eq : splitChild? row18909Orientation.signs box18909_1_gram42_run0 0 0 3 9 (-75519364409955) false = box18909_1_gram42_left := by decide +kernel

private def box18909_1_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram42_run0 0 0 3 9 (-75519364409955) true).map Grid.toRows)
private def box18909_1_gram42_right : Option (Grid 12) := box18909_1_gram42_rightRows.map Grid.ofRows
private theorem box18909_1_gram42_right_eq : splitChild? row18909Orientation.signs box18909_1_gram42_run0 0 0 3 9 (-75519364409955) true = box18909_1_gram42_right := by decide +kernel

private def box18909_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram42_left.bind (run row18909Orientation.signs 9 0x653265916391619464936193639253916390))).map Grid.toRows)
private def box18909_1_gram43_run0 : Option (Grid 12) := box18909_1_gram43_run0Rows.map Grid.ofRows
private theorem box18909_1_gram43_run0_eq : (box18909_1_gram42_left.bind (run row18909Orientation.signs 9 0x653265916391619464936193639253916390)) = box18909_1_gram43_run0 := by decide +kernel

private theorem box18909_1_gram43_run : box18909_1_gram42_left.bind (run row18909Orientation.signs 9 0x653265916391619464936193639253916390) = box18909_1_gram43_run0 :=
  box18909_1_gram43_run0_eq

def box18909_1_gram43 : Tree 12 := .close 9 0x653265916391619464936193639253916390
private theorem box18909_1_gram43_checked : box18909_1_gram43.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram42_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram43_run (by decide +kernel)

private def box18909_1_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram42_right.bind (run row18909Orientation.signs 17 0x61535362635261526532659163913210619465936493619363924391639021303210))).map Grid.toRows)
private def box18909_1_gram44_run0 : Option (Grid 12) := box18909_1_gram44_run0Rows.map Grid.ofRows
private theorem box18909_1_gram44_run0_eq : (box18909_1_gram42_right.bind (run row18909Orientation.signs 17 0x61535362635261526532659163913210619465936493619363924391639021303210)) = box18909_1_gram44_run0 := by decide +kernel

private theorem box18909_1_gram44_run : box18909_1_gram42_right.bind (run row18909Orientation.signs 17 0x61535362635261526532659163913210619465936493619363924391639021303210) = box18909_1_gram44_run0 :=
  box18909_1_gram44_run0_eq

def box18909_1_gram44 : Tree 12 := .close 17 0x61535362635261526532659163913210619465936493619363924391639021303210
private theorem box18909_1_gram44_checked : box18909_1_gram44.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram42_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram44_run (by decide +kernel)

def box18909_1_gram42 : Tree 12 := .split 6 0x215360929051503192535391 3 9 (-75519364409955) box18909_1_gram43 box18909_1_gram44
private theorem box18909_1_gram42_checked : box18909_1_gram42.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram41_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram42_run box18909_1_gram42_left_eq box18909_1_gram42_right_eq box18909_1_gram43_checked box18909_1_gram44_checked

private def box18909_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram41_right.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
private def box18909_1_gram45_run0 : Option (Grid 12) := box18909_1_gram45_run0Rows.map Grid.ofRows
private theorem box18909_1_gram45_run0_eq : (box18909_1_gram41_right.bind (run row18909Orientation.signs 1 0x9051)) = box18909_1_gram45_run0 := by decide +kernel

private theorem box18909_1_gram45_run : box18909_1_gram41_right.bind (run row18909Orientation.signs 1 0x9051) = box18909_1_gram45_run0 :=
  box18909_1_gram45_run0_eq

private def box18909_1_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram45_run0 0 0 3 9 (-75519364409955) false).map Grid.toRows)
private def box18909_1_gram45_left : Option (Grid 12) := box18909_1_gram45_leftRows.map Grid.ofRows
private theorem box18909_1_gram45_left_eq : splitChild? row18909Orientation.signs box18909_1_gram45_run0 0 0 3 9 (-75519364409955) false = box18909_1_gram45_left := by decide +kernel

private def box18909_1_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram45_run0 0 0 3 9 (-75519364409955) true).map Grid.toRows)
private def box18909_1_gram45_right : Option (Grid 12) := box18909_1_gram45_rightRows.map Grid.ofRows
private theorem box18909_1_gram45_right_eq : splitChild? row18909Orientation.signs box18909_1_gram45_run0 0 0 3 9 (-75519364409955) true = box18909_1_gram45_right := by decide +kernel

private def box18909_1_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram45_left.bind (run row18909Orientation.signs 12 0x916561946453615265323210639765932153539143916390))).map Grid.toRows)
private def box18909_1_gram46_run0 : Option (Grid 12) := box18909_1_gram46_run0Rows.map Grid.ofRows
private theorem box18909_1_gram46_run0_eq : (box18909_1_gram45_left.bind (run row18909Orientation.signs 12 0x916561946453615265323210639765932153539143916390)) = box18909_1_gram46_run0 := by decide +kernel

private theorem box18909_1_gram46_run : box18909_1_gram45_left.bind (run row18909Orientation.signs 12 0x916561946453615265323210639765932153539143916390) = box18909_1_gram46_run0 :=
  box18909_1_gram46_run0_eq

def box18909_1_gram46 : Tree 12 := .close 12 0x916561946453615265323210639765932153539143916390
private theorem box18909_1_gram46_checked : box18909_1_gram46.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram45_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram46_run (by decide +kernel)

private def box18909_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram45_right.bind (run row18909Orientation.signs 15 0x916565946194645361526532639161946593649363926390609292534391))).map Grid.toRows)
private def box18909_1_gram47_run0 : Option (Grid 12) := box18909_1_gram47_run0Rows.map Grid.ofRows
private theorem box18909_1_gram47_run0_eq : (box18909_1_gram45_right.bind (run row18909Orientation.signs 15 0x916565946194645361526532639161946593649363926390609292534391)) = box18909_1_gram47_run0 := by decide +kernel

private theorem box18909_1_gram47_run : box18909_1_gram45_right.bind (run row18909Orientation.signs 15 0x916565946194645361526532639161946593649363926390609292534391) = box18909_1_gram47_run0 :=
  box18909_1_gram47_run0_eq

def box18909_1_gram47 : Tree 12 := .close 15 0x916565946194645361526532639161946593649363926390609292534391
private theorem box18909_1_gram47_checked : box18909_1_gram47.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram45_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram47_run (by decide +kernel)

def box18909_1_gram45 : Tree 12 := .split 1 0x9051 3 9 (-75519364409955) box18909_1_gram46 box18909_1_gram47
private theorem box18909_1_gram45_checked : box18909_1_gram45.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram41_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram45_run box18909_1_gram45_left_eq box18909_1_gram45_right_eq box18909_1_gram46_checked box18909_1_gram47_checked

def box18909_1_gram41 : Tree 12 := .split 2 0x43515491 5 9 (21715933723102) box18909_1_gram42 box18909_1_gram45
private theorem box18909_1_gram41_checked : box18909_1_gram41.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram33_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram41_run box18909_1_gram41_left_eq box18909_1_gram41_right_eq box18909_1_gram42_checked box18909_1_gram45_checked

def box18909_1_gram33 : Tree 12 := .split 2 0x63979253 1 9 (46793312921539) box18909_1_gram34 box18909_1_gram41
private theorem box18909_1_gram33_checked : box18909_1_gram33.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram32_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram33_run box18909_1_gram33_left_eq box18909_1_gram33_right_eq box18909_1_gram34_checked box18909_1_gram41_checked

private theorem box18909_1_gram48_run : box18909_1_gram32_right.bind (run row18909Orientation.signs 0 0x0) = box18909_1_gram32_right :=
  run_from_zero row18909Orientation.signs 0 box18909_1_gram32_right

private def box18909_1_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram32_right 0 0 1 9 (46793312921539) false).map Grid.toRows)
private def box18909_1_gram48_left : Option (Grid 12) := box18909_1_gram48_leftRows.map Grid.ofRows
private theorem box18909_1_gram48_left_eq : splitChild? row18909Orientation.signs box18909_1_gram32_right 0 0 1 9 (46793312921539) false = box18909_1_gram48_left := by decide +kernel

private def box18909_1_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram32_right 0 0 1 9 (46793312921539) true).map Grid.toRows)
private def box18909_1_gram48_right : Option (Grid 12) := box18909_1_gram48_rightRows.map Grid.ofRows
private theorem box18909_1_gram48_right_eq : splitChild? row18909Orientation.signs box18909_1_gram32_right 0 0 1 9 (46793312921539) true = box18909_1_gram48_right := by decide +kernel

private def box18909_1_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram48_left.bind (run row18909Orientation.signs 32 0x2196a195617295327291a9712130321072962196a1956172953276917291a971213032102196a1956172953276917291a971213032107296a195a9719231213032102196a1956172953276917291a97192312130321072962196a1956172953276917291a97192312130321072962196a1756172753276912130321072962196617276917291923121303210729621966172769172919231213032107296219663726172769172919231213061203210729621536092905192315031213032106194215375915391))).map Grid.toRows)
private def box18909_1_gram49_run0 : Option (Grid 12) := box18909_1_gram49_run0Rows.map Grid.ofRows
private theorem box18909_1_gram49_run0_eq : (box18909_1_gram48_left.bind (run row18909Orientation.signs 32 0x2196a195617295327291a9712130321072962196a1956172953276917291a971213032102196a1956172953276917291a971213032107296a195a9719231213032102196a1956172953276917291a97192312130321072962196a1956172953276917291a97192312130321072962196a1756172753276912130321072962196617276917291923121303210729621966172769172919231213032107296219663726172769172919231213061203210729621536092905192315031213032106194215375915391)) = box18909_1_gram49_run0 := by decide +kernel

private def box18909_1_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram49_run0.bind (run row18909Orientation.signs 32 0x2196a195617295327291a9712130321072962196a1956172953276917291a971213032102196a1956172953276917291a971213032107296a195a9719231213032102196a1956172953276917291a97192312130321072962196a1956172953276917291a97192312130321072962196a17561727532769121303210729621966172769172919231))).map Grid.toRows)
private def box18909_1_gram49_run32 : Option (Grid 12) := box18909_1_gram49_run32Rows.map Grid.ofRows
private theorem box18909_1_gram49_run32_eq : (box18909_1_gram49_run0.bind (run row18909Orientation.signs 32 0x2196a195617295327291a9712130321072962196a1956172953276917291a971213032102196a1956172953276917291a971213032107296a195a9719231213032102196a1956172953276917291a97192312130321072962196a1956172953276917291a97192312130321072962196a17561727532769121303210729621966172769172919231)) = box18909_1_gram49_run32 := by decide +kernel

private def box18909_1_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram49_run32.bind (run row18909Orientation.signs 32 0x2196a195617295327291a9712130321072962196a1956172953276917291a971213032102196a1956172953276917291a971213032107296a195a9719231213032102196a1956172))).map Grid.toRows)
private def box18909_1_gram49_run64 : Option (Grid 12) := box18909_1_gram49_run64Rows.map Grid.ofRows
private theorem box18909_1_gram49_run64_eq : (box18909_1_gram49_run32.bind (run row18909Orientation.signs 32 0x2196a195617295327291a9712130321072962196a1956172953276917291a971213032102196a1956172953276917291a971213032107296a195a9719231213032102196a1956172)) = box18909_1_gram49_run64 := by decide +kernel

private def box18909_1_gram49_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram49_run64.bind (run row18909Orientation.signs 4 0x2196a19561729532))).map Grid.toRows)
private def box18909_1_gram49_run96 : Option (Grid 12) := box18909_1_gram49_run96Rows.map Grid.ofRows
private theorem box18909_1_gram49_run96_eq : (box18909_1_gram49_run64.bind (run row18909Orientation.signs 4 0x2196a19561729532)) = box18909_1_gram49_run96 := by decide +kernel

private theorem box18909_1_gram49_run : box18909_1_gram48_left.bind (run row18909Orientation.signs 100 0x2196a195617295327291a9712130321072962196a1956172953276917291a971213032102196a1956172953276917291a971213032107296a195a9719231213032102196a1956172953276917291a97192312130321072962196a1956172953276917291a97192312130321072962196a1756172753276912130321072962196617276917291923121303210729621966172769172919231213032107296219663726172769172919231213061203210729621536092905192315031213032106194215375915391) = box18909_1_gram49_run96 :=
  run_from_eq row18909Orientation.signs 32 68 0x2196a195617295327291a9712130321072962196a1956172953276917291a971213032102196a1956172953276917291a971213032107296a195a9719231213032102196a1956172953276917291a97192312130321072962196a1956172953276917291a97192312130321072962196a1756172753276912130321072962196617276917291923121303210729621966172769172919231213032107296219663726172769172919231213061203210729621536092905192315031213032106194215375915391 box18909_1_gram49_run0_eq (run_from_eq row18909Orientation.signs 32 36 0x2196a195617295327291a9712130321072962196a1956172953276917291a971213032102196a1956172953276917291a971213032107296a195a9719231213032102196a1956172953276917291a97192312130321072962196a1956172953276917291a97192312130321072962196a17561727532769121303210729621966172769172919231 box18909_1_gram49_run32_eq (run_from_eq row18909Orientation.signs 32 4 0x2196a195617295327291a9712130321072962196a1956172953276917291a971213032102196a1956172953276917291a971213032107296a195a9719231213032102196a1956172 box18909_1_gram49_run64_eq (box18909_1_gram49_run96_eq)))

private def box18909_1_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram49_run96 0 0 5 9 (20019780930440) false).map Grid.toRows)
private def box18909_1_gram49_left : Option (Grid 12) := box18909_1_gram49_leftRows.map Grid.ofRows
private theorem box18909_1_gram49_left_eq : splitChild? row18909Orientation.signs box18909_1_gram49_run96 0 0 5 9 (20019780930440) false = box18909_1_gram49_left := by decide +kernel

private def box18909_1_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram49_run96 0 0 5 9 (20019780930440) true).map Grid.toRows)
private def box18909_1_gram49_right : Option (Grid 12) := box18909_1_gram49_rightRows.map Grid.ofRows
private theorem box18909_1_gram49_right_eq : splitChild? row18909Orientation.signs box18909_1_gram49_run96 0 0 5 9 (20019780930440) true = box18909_1_gram49_right := by decide +kernel

private def box18909_1_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram49_left.bind (run row18909Orientation.signs 32 0x9862863263919871876086408140321086ba82baa2b882b687a3a873a273827380736172a3526032769163917291a251a680648087602130321086ba72962196a395a19587a3a8736172a3526032a691769163917291a971a671a25187602130321086ba72962196a395a195a873a0736172a3526032a691769163917291a971a671a2518760213032102196a395a195617260327691649163917291a971405121303210b29672962196b9a5a195709392536172769154917291a9719051502121303210))).map Grid.toRows)
private def box18909_1_gram50_run0 : Option (Grid 12) := box18909_1_gram50_run0Rows.map Grid.ofRows
private theorem box18909_1_gram50_run0_eq : (box18909_1_gram49_left.bind (run row18909Orientation.signs 32 0x9862863263919871876086408140321086ba82baa2b882b687a3a873a273827380736172a3526032769163917291a251a680648087602130321086ba72962196a395a19587a3a8736172a3526032a691769163917291a971a671a25187602130321086ba72962196a395a195a873a0736172a3526032a691769163917291a971a671a2518760213032102196a395a195617260327691649163917291a971405121303210b29672962196b9a5a195709392536172769154917291a9719051502121303210)) = box18909_1_gram50_run0 := by decide +kernel

private def box18909_1_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram50_run0.bind (run row18909Orientation.signs 32 0x9862863263919871876086408140321086ba82baa2b882b687a3a873a273827380736172a3526032769163917291a251a680648087602130321086ba72962196a395a19587a3a8736172a3526032a691769163917291a971a671a25187602130321086ba72962196a395a195a873a0736172a3526032a691769163917291a971a671a251))).map Grid.toRows)
private def box18909_1_gram50_run32 : Option (Grid 12) := box18909_1_gram50_run32Rows.map Grid.ofRows
private theorem box18909_1_gram50_run32_eq : (box18909_1_gram50_run0.bind (run row18909Orientation.signs 32 0x9862863263919871876086408140321086ba82baa2b882b687a3a873a273827380736172a3526032769163917291a251a680648087602130321086ba72962196a395a19587a3a8736172a3526032a691769163917291a971a671a25187602130321086ba72962196a395a195a873a0736172a3526032a691769163917291a971a671a251)) = box18909_1_gram50_run32 := by decide +kernel

private def box18909_1_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram50_run32.bind (run row18909Orientation.signs 32 0x9862863263919871876086408140321086ba82baa2b882b687a3a873a273827380736172a3526032769163917291a251a680648087602130321086ba72962196a395a195))).map Grid.toRows)
private def box18909_1_gram50_run64 : Option (Grid 12) := box18909_1_gram50_run64Rows.map Grid.ofRows
private theorem box18909_1_gram50_run64_eq : (box18909_1_gram50_run32.bind (run row18909Orientation.signs 32 0x9862863263919871876086408140321086ba82baa2b882b687a3a873a273827380736172a3526032769163917291a251a680648087602130321086ba72962196a395a195)) = box18909_1_gram50_run64 := by decide +kernel

private def box18909_1_gram50_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram50_run64.bind (run row18909Orientation.signs 2 0x98628632))).map Grid.toRows)
private def box18909_1_gram50_run96 : Option (Grid 12) := box18909_1_gram50_run96Rows.map Grid.ofRows
private theorem box18909_1_gram50_run96_eq : (box18909_1_gram50_run64.bind (run row18909Orientation.signs 2 0x98628632)) = box18909_1_gram50_run96 := by decide +kernel

private theorem box18909_1_gram50_run : box18909_1_gram49_left.bind (run row18909Orientation.signs 98 0x9862863263919871876086408140321086ba82baa2b882b687a3a873a273827380736172a3526032769163917291a251a680648087602130321086ba72962196a395a19587a3a8736172a3526032a691769163917291a971a671a25187602130321086ba72962196a395a195a873a0736172a3526032a691769163917291a971a671a2518760213032102196a395a195617260327691649163917291a971405121303210b29672962196b9a5a195709392536172769154917291a9719051502121303210) = box18909_1_gram50_run96 :=
  run_from_eq row18909Orientation.signs 32 66 0x9862863263919871876086408140321086ba82baa2b882b687a3a873a273827380736172a3526032769163917291a251a680648087602130321086ba72962196a395a19587a3a8736172a3526032a691769163917291a971a671a25187602130321086ba72962196a395a195a873a0736172a3526032a691769163917291a971a671a2518760213032102196a395a195617260327691649163917291a971405121303210b29672962196b9a5a195709392536172769154917291a9719051502121303210 box18909_1_gram50_run0_eq (run_from_eq row18909Orientation.signs 32 34 0x9862863263919871876086408140321086ba82baa2b882b687a3a873a273827380736172a3526032769163917291a251a680648087602130321086ba72962196a395a19587a3a8736172a3526032a691769163917291a971a671a25187602130321086ba72962196a395a195a873a0736172a3526032a691769163917291a971a671a251 box18909_1_gram50_run32_eq (run_from_eq row18909Orientation.signs 32 2 0x9862863263919871876086408140321086ba82baa2b882b687a3a873a273827380736172a3526032769163917291a251a680648087602130321086ba72962196a395a195 box18909_1_gram50_run64_eq (box18909_1_gram50_run96_eq)))

def box18909_1_gram50 : Tree 12 := .close 98 0x9862863263919871876086408140321086ba82baa2b882b687a3a873a273827380736172a3526032769163917291a251a680648087602130321086ba72962196a395a19587a3a8736172a3526032a691769163917291a971a671a25187602130321086ba72962196a395a195a873a0736172a3526032a691769163917291a971a671a2518760213032102196a395a195617260327691649163917291a971405121303210b29672962196b9a5a195709392536172769154917291a9719051502121303210
private theorem box18909_1_gram50_checked : box18909_1_gram50.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram49_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram50_run (by decide +kernel)

private def box18909_1_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram49_right.bind (run row18909Orientation.signs 5 0x21966194913264919251))).map Grid.toRows)
private def box18909_1_gram51_run0 : Option (Grid 12) := box18909_1_gram51_run0Rows.map Grid.ofRows
private theorem box18909_1_gram51_run0_eq : (box18909_1_gram49_right.bind (run row18909Orientation.signs 5 0x21966194913264919251)) = box18909_1_gram51_run0 := by decide +kernel

private theorem box18909_1_gram51_run : box18909_1_gram49_right.bind (run row18909Orientation.signs 5 0x21966194913264919251) = box18909_1_gram51_run0 :=
  box18909_1_gram51_run0_eq

def box18909_1_gram51 : Tree 12 := .close 5 0x21966194913264919251
private theorem box18909_1_gram51_checked : box18909_1_gram51.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram49_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram51_run (by decide +kernel)

def box18909_1_gram49 : Tree 12 := .split 100 0x2196a195617295327291a9712130321072962196a1956172953276917291a971213032102196a1956172953276917291a971213032107296a195a9719231213032102196a1956172953276917291a97192312130321072962196a1956172953276917291a97192312130321072962196a1756172753276912130321072962196617276917291923121303210729621966172769172919231213032107296219663726172769172919231213061203210729621536092905192315031213032106194215375915391 5 9 (20019780930440) box18909_1_gram50 box18909_1_gram51
private theorem box18909_1_gram49_checked : box18909_1_gram49.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram48_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram49_run box18909_1_gram49_left_eq box18909_1_gram49_right_eq box18909_1_gram50_checked box18909_1_gram51_checked

private def box18909_1_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram48_right.bind (run row18909Orientation.signs 4 0x4391439554919031))).map Grid.toRows)
private def box18909_1_gram52_run0 : Option (Grid 12) := box18909_1_gram52_run0Rows.map Grid.ofRows
private theorem box18909_1_gram52_run0_eq : (box18909_1_gram48_right.bind (run row18909Orientation.signs 4 0x4391439554919031)) = box18909_1_gram52_run0 := by decide +kernel

private theorem box18909_1_gram52_run : box18909_1_gram48_right.bind (run row18909Orientation.signs 4 0x4391439554919031) = box18909_1_gram52_run0 :=
  box18909_1_gram52_run0_eq

private def box18909_1_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram52_run0 0 0 5 9 (21715933723102) false).map Grid.toRows)
private def box18909_1_gram52_left : Option (Grid 12) := box18909_1_gram52_leftRows.map Grid.ofRows
private theorem box18909_1_gram52_left_eq : splitChild? row18909Orientation.signs box18909_1_gram52_run0 0 0 5 9 (21715933723102) false = box18909_1_gram52_left := by decide +kernel

private def box18909_1_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram52_run0 0 0 5 9 (21715933723102) true).map Grid.toRows)
private def box18909_1_gram52_right : Option (Grid 12) := box18909_1_gram52_rightRows.map Grid.ofRows
private theorem box18909_1_gram52_right_eq : splitChild? row18909Orientation.signs box18909_1_gram52_run0 0 0 5 9 (21715933723102) true = box18909_1_gram52_right := by decide +kernel

private def box18909_1_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram52_left.bind (run row18909Orientation.signs 29 0x71535362716275326591639172617631632121306120321021966194649361936352605265916594619465936493639263906120609272969253))).map Grid.toRows)
private def box18909_1_gram53_run0 : Option (Grid 12) := box18909_1_gram53_run0Rows.map Grid.ofRows
private theorem box18909_1_gram53_run0_eq : (box18909_1_gram52_left.bind (run row18909Orientation.signs 29 0x71535362716275326591639172617631632121306120321021966194649361936352605265916594619465936493639263906120609272969253)) = box18909_1_gram53_run0 := by decide +kernel

private theorem box18909_1_gram53_run : box18909_1_gram52_left.bind (run row18909Orientation.signs 29 0x71535362716275326591639172617631632121306120321021966194649361936352605265916594619465936493639263906120609272969253) = box18909_1_gram53_run0 :=
  box18909_1_gram53_run0_eq

def box18909_1_gram53 : Tree 12 := .close 29 0x71535362716275326591639172617631632121306120321021966194649361936352605265916594619465936493639263906120609272969253
private theorem box18909_1_gram53_checked : box18909_1_gram53.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram52_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram53_run (by decide +kernel)

private def box18909_1_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram52_right.bind (run row18909Orientation.signs 3 0x609292539051))).map Grid.toRows)
private def box18909_1_gram54_run0 : Option (Grid 12) := box18909_1_gram54_run0Rows.map Grid.ofRows
private theorem box18909_1_gram54_run0_eq : (box18909_1_gram52_right.bind (run row18909Orientation.signs 3 0x609292539051)) = box18909_1_gram54_run0 := by decide +kernel

private theorem box18909_1_gram54_run : box18909_1_gram52_right.bind (run row18909Orientation.signs 3 0x609292539051) = box18909_1_gram54_run0 :=
  box18909_1_gram54_run0_eq

private def box18909_1_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram54_run0 0 0 3 9 (-34960277623079) false).map Grid.toRows)
private def box18909_1_gram54_left : Option (Grid 12) := box18909_1_gram54_leftRows.map Grid.ofRows
private theorem box18909_1_gram54_left_eq : splitChild? row18909Orientation.signs box18909_1_gram54_run0 0 0 3 9 (-34960277623079) false = box18909_1_gram54_left := by decide +kernel

private def box18909_1_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram54_run0 0 0 3 9 (-34960277623079) true).map Grid.toRows)
private def box18909_1_gram54_right : Option (Grid 12) := box18909_1_gram54_rightRows.map Grid.ofRows
private theorem box18909_1_gram54_right_eq : splitChild? row18909Orientation.signs box18909_1_gram54_run0 0 0 3 9 (-34960277623079) true = box18909_1_gram54_right := by decide +kernel

private def box18909_1_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram54_left.bind (run row18909Orientation.signs 17 0x61526532659163913210219661946593649361936352659161946493619363926390))).map Grid.toRows)
private def box18909_1_gram55_run0 : Option (Grid 12) := box18909_1_gram55_run0Rows.map Grid.ofRows
private theorem box18909_1_gram55_run0_eq : (box18909_1_gram54_left.bind (run row18909Orientation.signs 17 0x61526532659163913210219661946593649361936352659161946493619363926390)) = box18909_1_gram55_run0 := by decide +kernel

private theorem box18909_1_gram55_run : box18909_1_gram54_left.bind (run row18909Orientation.signs 17 0x61526532659163913210219661946593649361936352659161946493619363926390) = box18909_1_gram55_run0 :=
  box18909_1_gram55_run0_eq

def box18909_1_gram55 : Tree 12 := .close 17 0x61526532659163913210219661946593649361936352659161946493619363926390
private theorem box18909_1_gram55_checked : box18909_1_gram55.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram54_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram55_run (by decide +kernel)

private def box18909_1_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram54_right.bind (run row18909Orientation.signs 24 0x312021966194925364726172769172914231213032104296749576937593649372936193925321536392539143916390))).map Grid.toRows)
private def box18909_1_gram56_run0 : Option (Grid 12) := box18909_1_gram56_run0Rows.map Grid.ofRows
private theorem box18909_1_gram56_run0_eq : (box18909_1_gram54_right.bind (run row18909Orientation.signs 24 0x312021966194925364726172769172914231213032104296749576937593649372936193925321536392539143916390)) = box18909_1_gram56_run0 := by decide +kernel

private theorem box18909_1_gram56_run : box18909_1_gram54_right.bind (run row18909Orientation.signs 24 0x312021966194925364726172769172914231213032104296749576937593649372936193925321536392539143916390) = box18909_1_gram56_run0 :=
  box18909_1_gram56_run0_eq

def box18909_1_gram56 : Tree 12 := .close 24 0x312021966194925364726172769172914231213032104296749576937593649372936193925321536392539143916390
private theorem box18909_1_gram56_checked : box18909_1_gram56.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram54_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram56_run (by decide +kernel)

def box18909_1_gram54 : Tree 12 := .split 3 0x609292539051 3 9 (-34960277623079) box18909_1_gram55 box18909_1_gram56
private theorem box18909_1_gram54_checked : box18909_1_gram54.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram52_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram54_run box18909_1_gram54_left_eq box18909_1_gram54_right_eq box18909_1_gram55_checked box18909_1_gram56_checked

def box18909_1_gram52 : Tree 12 := .split 4 0x4391439554919031 5 9 (21715933723102) box18909_1_gram53 box18909_1_gram54
private theorem box18909_1_gram52_checked : box18909_1_gram52.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram48_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram52_run box18909_1_gram52_left_eq box18909_1_gram52_right_eq box18909_1_gram53_checked box18909_1_gram54_checked

def box18909_1_gram48 : Tree 12 := .split 0 0x0 1 9 (46793312921539) box18909_1_gram49 box18909_1_gram52
private theorem box18909_1_gram48_checked : box18909_1_gram48.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram32_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram48_run box18909_1_gram48_left_eq box18909_1_gram48_right_eq box18909_1_gram49_checked box18909_1_gram52_checked

def box18909_1_gram32 : Tree 12 := .split 0 0x0 3 9 (-55239821016517) box18909_1_gram33 box18909_1_gram48
theorem box18909_1_gram32_checked : box18909_1_gram32.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram20_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram32_run box18909_1_gram32_left_eq box18909_1_gram32_right_eq box18909_1_gram33_checked box18909_1_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
