module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21945Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21945Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21945 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21945_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21945Pattern row21945Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box21945_7_start : Option (Grid 12) := box21945_7_startRows.map Grid.ofRows
private theorem box21945_7_start_eq : (some (angleStart row21945Pattern row21945Cuts (208590549928640, 208959985835573))) = box21945_7_start := by decide +kernel

private def box21945_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_7_start.bind (run row21945Orientation.signs 10 0x21303210a264a064706421534381325185312130))).map Grid.toRows)
private def box21945_7_gram0_run0 : Option (Grid 12) := box21945_7_gram0_run0Rows.map Grid.ofRows
private theorem box21945_7_gram0_run0_eq : (box21945_7_start.bind (run row21945Orientation.signs 10 0x21303210a264a064706421534381325185312130)) = box21945_7_gram0_run0 := by decide +kernel

private theorem box21945_7_gram0_run : box21945_7_start.bind (run row21945Orientation.signs 10 0x21303210a264a064706421534381325185312130) = box21945_7_gram0_run0 :=
  box21945_7_gram0_run0_eq

private def box21945_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_7_gram0_run0 0 0 1 2 (86925018051160) false).map Grid.toRows)
private def box21945_7_gram0_left : Option (Grid 12) := box21945_7_gram0_leftRows.map Grid.ofRows
private theorem box21945_7_gram0_left_eq : splitChild? row21945Orientation.signs box21945_7_gram0_run0 0 0 1 2 (86925018051160) false = box21945_7_gram0_left := by decide +kernel

private def box21945_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_7_gram0_run0 0 0 1 2 (86925018051160) true).map Grid.toRows)
private def box21945_7_gram0_right : Option (Grid 12) := box21945_7_gram0_rightRows.map Grid.ofRows
private theorem box21945_7_gram0_right_eq : splitChild? row21945Orientation.signs box21945_7_gram0_run0 0 0 1 2 (86925018051160) true = box21945_7_gram0_right := by decide +kernel

private def box21945_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_7_gram0_left.bind (run row21945Orientation.signs 18 0x904360727042435140519460607270425432405154314321502121536172325154215321))).map Grid.toRows)
private def box21945_7_gram1_run0 : Option (Grid 12) := box21945_7_gram1_run0Rows.map Grid.ofRows
private theorem box21945_7_gram1_run0_eq : (box21945_7_gram0_left.bind (run row21945Orientation.signs 18 0x904360727042435140519460607270425432405154314321502121536172325154215321)) = box21945_7_gram1_run0 := by decide +kernel

private theorem box21945_7_gram1_run : box21945_7_gram0_left.bind (run row21945Orientation.signs 18 0x904360727042435140519460607270425432405154314321502121536172325154215321) = box21945_7_gram1_run0 :=
  box21945_7_gram1_run0_eq

private def box21945_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_7_gram1_run0 0 0 1 2 (71869896230818) false).map Grid.toRows)
private def box21945_7_gram1_left : Option (Grid 12) := box21945_7_gram1_leftRows.map Grid.ofRows
private theorem box21945_7_gram1_left_eq : splitChild? row21945Orientation.signs box21945_7_gram1_run0 0 0 1 2 (71869896230818) false = box21945_7_gram1_left := by decide +kernel

private def box21945_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_7_gram1_run0 0 0 1 2 (71869896230818) true).map Grid.toRows)
private def box21945_7_gram1_right : Option (Grid 12) := box21945_7_gram1_rightRows.map Grid.ofRows
private theorem box21945_7_gram1_right_eq : splitChild? row21945Orientation.signs box21945_7_gram1_run0 0 0 1 2 (71869896230818) true = box21945_7_gram1_right := by decide +kernel

private def box21945_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_7_gram1_left.bind (run row21945Orientation.signs 6 0x421040324351325154214321))).map Grid.toRows)
private def box21945_7_gram2_run0 : Option (Grid 12) := box21945_7_gram2_run0Rows.map Grid.ofRows
private theorem box21945_7_gram2_run0_eq : (box21945_7_gram1_left.bind (run row21945Orientation.signs 6 0x421040324351325154214321)) = box21945_7_gram2_run0 := by decide +kernel

private theorem box21945_7_gram2_run : box21945_7_gram1_left.bind (run row21945Orientation.signs 6 0x421040324351325154214321) = box21945_7_gram2_run0 :=
  box21945_7_gram2_run0_eq

def box21945_7_gram2 : Tree 12 := .close 6 0x421040324351325154214321
private theorem box21945_7_gram2_checked : box21945_7_gram2.checkToFrom row21945Orientation.signs (fun _ => false) box21945_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box21945_7_gram2_run (by decide +kernel)

private def box21945_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_7_gram1_right.bind (run row21945Orientation.signs 32 0x40a990a6a096a9b5a6858675a0656590a960a64095baa5b985a6a586a9b5a974a054a75195baa5b985a6a586a9b5a15486718571a94095baa5b9a9b5a0549543a142853281329460a94095baa5b9a586a286a086a974a0549543904386718571827197609460a9409510a5b9a086a784a974a0548493954390438532843281328032987186718271976094609160a9409510a5b9a586a086a784a9748493954390438532843281328032987186718271976094609160a9409510a086a7848493904375328432813280329871867182719760946091607164917391439043607265427342614270424051542153214321502194603210))).map Grid.toRows)
private def box21945_7_gram3_run0 : Option (Grid 12) := box21945_7_gram3_run0Rows.map Grid.ofRows
private theorem box21945_7_gram3_run0_eq : (box21945_7_gram1_right.bind (run row21945Orientation.signs 32 0x40a990a6a096a9b5a6858675a0656590a960a64095baa5b985a6a586a9b5a974a054a75195baa5b985a6a586a9b5a15486718571a94095baa5b9a9b5a0549543a142853281329460a94095baa5b9a586a286a086a974a0549543904386718571827197609460a9409510a5b9a086a784a974a0548493954390438532843281328032987186718271976094609160a9409510a5b9a586a086a784a9748493954390438532843281328032987186718271976094609160a9409510a086a7848493904375328432813280329871867182719760946091607164917391439043607265427342614270424051542153214321502194603210)) = box21945_7_gram3_run0 := by decide +kernel

private def box21945_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_7_gram3_run0.bind (run row21945Orientation.signs 32 0x40a990a6a096a9b5a6858675a0656590a960a64095baa5b985a6a586a9b5a974a054a75195baa5b985a6a586a9b5a15486718571a94095baa5b9a9b5a0549543a142853281329460a94095baa5b9a586a286a086a974a0549543904386718571827197609460a9409510a5b9a086a784a974a0548493954390438532843281328032987186718271976094609160a9409510a5b9a586a086a784a9748493954390438532843281328032987186718271976094609160))).map Grid.toRows)
private def box21945_7_gram3_run32 : Option (Grid 12) := box21945_7_gram3_run32Rows.map Grid.ofRows
private theorem box21945_7_gram3_run32_eq : (box21945_7_gram3_run0.bind (run row21945Orientation.signs 32 0x40a990a6a096a9b5a6858675a0656590a960a64095baa5b985a6a586a9b5a974a054a75195baa5b985a6a586a9b5a15486718571a94095baa5b9a9b5a0549543a142853281329460a94095baa5b9a586a286a086a974a0549543904386718571827197609460a9409510a5b9a086a784a974a0548493954390438532843281328032987186718271976094609160a9409510a5b9a586a086a784a9748493954390438532843281328032987186718271976094609160)) = box21945_7_gram3_run32 := by decide +kernel

private def box21945_7_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_7_gram3_run32.bind (run row21945Orientation.signs 32 0x40a990a6a096a9b5a6858675a0656590a960a64095baa5b985a6a586a9b5a974a054a75195baa5b985a6a586a9b5a15486718571a94095baa5b9a9b5a0549543a142853281329460a94095baa5b9a586a286a086a974a0549543904386718571827197609460a9409510a5b9a086a784a974a0548493))).map Grid.toRows)
private def box21945_7_gram3_run64 : Option (Grid 12) := box21945_7_gram3_run64Rows.map Grid.ofRows
private theorem box21945_7_gram3_run64_eq : (box21945_7_gram3_run32.bind (run row21945Orientation.signs 32 0x40a990a6a096a9b5a6858675a0656590a960a64095baa5b985a6a586a9b5a974a054a75195baa5b985a6a586a9b5a15486718571a94095baa5b9a9b5a0549543a142853281329460a94095baa5b9a586a286a086a974a0549543904386718571827197609460a9409510a5b9a086a784a974a0548493)) = box21945_7_gram3_run64 := by decide +kernel

private def box21945_7_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_7_gram3_run64.bind (run row21945Orientation.signs 27 0x40a990a6a096a9b5a6858675a0656590a960a64095baa5b985a6a586a9b5a974a054a75195baa5b985a6a586a9b5a15486718571a940))).map Grid.toRows)
private def box21945_7_gram3_run96 : Option (Grid 12) := box21945_7_gram3_run96Rows.map Grid.ofRows
private theorem box21945_7_gram3_run96_eq : (box21945_7_gram3_run64.bind (run row21945Orientation.signs 27 0x40a990a6a096a9b5a6858675a0656590a960a64095baa5b985a6a586a9b5a974a054a75195baa5b985a6a586a9b5a15486718571a940)) = box21945_7_gram3_run96 := by decide +kernel

private theorem box21945_7_gram3_run : box21945_7_gram1_right.bind (run row21945Orientation.signs 123 0x40a990a6a096a9b5a6858675a0656590a960a64095baa5b985a6a586a9b5a974a054a75195baa5b985a6a586a9b5a15486718571a94095baa5b9a9b5a0549543a142853281329460a94095baa5b9a586a286a086a974a0549543904386718571827197609460a9409510a5b9a086a784a974a0548493954390438532843281328032987186718271976094609160a9409510a5b9a586a086a784a9748493954390438532843281328032987186718271976094609160a9409510a086a7848493904375328432813280329871867182719760946091607164917391439043607265427342614270424051542153214321502194603210) = box21945_7_gram3_run96 :=
  run_from_eq row21945Orientation.signs 32 91 0x40a990a6a096a9b5a6858675a0656590a960a64095baa5b985a6a586a9b5a974a054a75195baa5b985a6a586a9b5a15486718571a94095baa5b9a9b5a0549543a142853281329460a94095baa5b9a586a286a086a974a0549543904386718571827197609460a9409510a5b9a086a784a974a0548493954390438532843281328032987186718271976094609160a9409510a5b9a586a086a784a9748493954390438532843281328032987186718271976094609160a9409510a086a7848493904375328432813280329871867182719760946091607164917391439043607265427342614270424051542153214321502194603210 box21945_7_gram3_run0_eq (run_from_eq row21945Orientation.signs 32 59 0x40a990a6a096a9b5a6858675a0656590a960a64095baa5b985a6a586a9b5a974a054a75195baa5b985a6a586a9b5a15486718571a94095baa5b9a9b5a0549543a142853281329460a94095baa5b9a586a286a086a974a0549543904386718571827197609460a9409510a5b9a086a784a974a0548493954390438532843281328032987186718271976094609160a9409510a5b9a586a086a784a9748493954390438532843281328032987186718271976094609160 box21945_7_gram3_run32_eq (run_from_eq row21945Orientation.signs 32 27 0x40a990a6a096a9b5a6858675a0656590a960a64095baa5b985a6a586a9b5a974a054a75195baa5b985a6a586a9b5a15486718571a94095baa5b9a9b5a0549543a142853281329460a94095baa5b9a586a286a086a974a0549543904386718571827197609460a9409510a5b9a086a784a974a0548493 box21945_7_gram3_run64_eq (box21945_7_gram3_run96_eq)))

def box21945_7_gram3 : Tree 12 := .close 123 0x40a990a6a096a9b5a6858675a0656590a960a64095baa5b985a6a586a9b5a974a054a75195baa5b985a6a586a9b5a15486718571a94095baa5b9a9b5a0549543a142853281329460a94095baa5b9a586a286a086a974a0549543904386718571827197609460a9409510a5b9a086a784a974a0548493954390438532843281328032987186718271976094609160a9409510a5b9a586a086a784a9748493954390438532843281328032987186718271976094609160a9409510a086a7848493904375328432813280329871867182719760946091607164917391439043607265427342614270424051542153214321502194603210
private theorem box21945_7_gram3_checked : box21945_7_gram3.checkToFrom row21945Orientation.signs (fun _ => false) box21945_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box21945_7_gram3_run (by decide +kernel)

def box21945_7_gram1 : Tree 12 := .split 18 0x904360727042435140519460607270425432405154314321502121536172325154215321 1 2 (71869896230818) box21945_7_gram2 box21945_7_gram3
private theorem box21945_7_gram1_checked : box21945_7_gram1.checkToFrom row21945Orientation.signs (fun _ => false) box21945_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box21945_7_gram1_run box21945_7_gram1_left_eq box21945_7_gram1_right_eq box21945_7_gram2_checked box21945_7_gram3_checked

private def box21945_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_7_gram0_right.bind (run row21945Orientation.signs 25 0x8132537182719460213032107164607261427042813282714051542150212130321021303210617271425431432121303210))).map Grid.toRows)
private def box21945_7_gram4_run0 : Option (Grid 12) := box21945_7_gram4_run0Rows.map Grid.ofRows
private theorem box21945_7_gram4_run0_eq : (box21945_7_gram0_right.bind (run row21945Orientation.signs 25 0x8132537182719460213032107164607261427042813282714051542150212130321021303210617271425431432121303210)) = box21945_7_gram4_run0 := by decide +kernel

private theorem box21945_7_gram4_run : box21945_7_gram0_right.bind (run row21945Orientation.signs 25 0x8132537182719460213032107164607261427042813282714051542150212130321021303210617271425431432121303210) = box21945_7_gram4_run0 :=
  box21945_7_gram4_run0_eq

private def box21945_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_7_gram4_run0 0 0 1 2 (96742560699487) false).map Grid.toRows)
private def box21945_7_gram4_left : Option (Grid 12) := box21945_7_gram4_leftRows.map Grid.ofRows
private theorem box21945_7_gram4_left_eq : splitChild? row21945Orientation.signs box21945_7_gram4_run0 0 0 1 2 (96742560699487) false = box21945_7_gram4_left := by decide +kernel

private def box21945_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_7_gram4_run0 0 0 1 2 (96742560699487) true).map Grid.toRows)
private def box21945_7_gram4_right : Option (Grid 12) := box21945_7_gram4_rightRows.map Grid.ofRows
private theorem box21945_7_gram4_right_eq : splitChild? row21945Orientation.signs box21945_7_gram4_run0 0 0 1 2 (96742560699487) true = box21945_7_gram4_right := by decide +kernel

private def box21945_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_7_gram4_left.bind (run row21945Orientation.signs 32 0xa6b5b6a5b695659395baa5b9a586a9b5a974954386719571857165719760a5609460a086a784917380739043637260726542734271426142704275328432813282315421732153214321502140213210))).map Grid.toRows)
private def box21945_7_gram5_run0 : Option (Grid 12) := box21945_7_gram5_run0Rows.map Grid.ofRows
private theorem box21945_7_gram5_run0_eq : (box21945_7_gram4_left.bind (run row21945Orientation.signs 32 0xa6b5b6a5b695659395baa5b9a586a9b5a974954386719571857165719760a5609460a086a784917380739043637260726542734271426142704275328432813282315421732153214321502140213210)) = box21945_7_gram5_run0 := by decide +kernel

private def box21945_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_7_gram5_run0.bind (run row21945Orientation.signs 8 0xa6b5b6a5b695659395baa5b9a586a9b5))).map Grid.toRows)
private def box21945_7_gram5_run32 : Option (Grid 12) := box21945_7_gram5_run32Rows.map Grid.ofRows
private theorem box21945_7_gram5_run32_eq : (box21945_7_gram5_run0.bind (run row21945Orientation.signs 8 0xa6b5b6a5b695659395baa5b9a586a9b5)) = box21945_7_gram5_run32 := by decide +kernel

private theorem box21945_7_gram5_run : box21945_7_gram4_left.bind (run row21945Orientation.signs 40 0xa6b5b6a5b695659395baa5b9a586a9b5a974954386719571857165719760a5609460a086a784917380739043637260726542734271426142704275328432813282315421732153214321502140213210) = box21945_7_gram5_run32 :=
  run_from_eq row21945Orientation.signs 32 8 0xa6b5b6a5b695659395baa5b9a586a9b5a974954386719571857165719760a5609460a086a784917380739043637260726542734271426142704275328432813282315421732153214321502140213210 box21945_7_gram5_run0_eq (box21945_7_gram5_run32_eq)

def box21945_7_gram5 : Tree 12 := .close 40 0xa6b5b6a5b695659395baa5b9a586a9b5a974954386719571857165719760a5609460a086a784917380739043637260726542734271426142704275328432813282315421732153214321502140213210
private theorem box21945_7_gram5_checked : box21945_7_gram5.checkToFrom row21945Orientation.signs (fun _ => false) box21945_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box21945_7_gram5_run (by decide +kernel)

private def box21945_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_7_gram4_right.bind (run row21945Orientation.signs 32 0xa096a086a9b5a674a754908395738073986386726372607270427532987153718271976182314031732153214321a560a64021303210a5b9a086a9b573858675a974a674a783a573957385739173807394639163a7436572637260726542a3427142614270427532813282714051853182315421732153214321502121303210))).map Grid.toRows)
private def box21945_7_gram6_run0 : Option (Grid 12) := box21945_7_gram6_run0Rows.map Grid.ofRows
private theorem box21945_7_gram6_run0_eq : (box21945_7_gram4_right.bind (run row21945Orientation.signs 32 0xa096a086a9b5a674a754908395738073986386726372607270427532987153718271976182314031732153214321a560a64021303210a5b9a086a9b573858675a974a674a783a573957385739173807394639163a7436572637260726542a3427142614270427532813282714051853182315421732153214321502121303210)) = box21945_7_gram6_run0 := by decide +kernel

private def box21945_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_7_gram6_run0.bind (run row21945Orientation.signs 32 0xa096a086a9b5a674a754908395738073986386726372607270427532987153718271976182314031732153214321a560a64021303210a5b9a086a9b573858675))).map Grid.toRows)
private def box21945_7_gram6_run32 : Option (Grid 12) := box21945_7_gram6_run32Rows.map Grid.ofRows
private theorem box21945_7_gram6_run32_eq : (box21945_7_gram6_run0.bind (run row21945Orientation.signs 32 0xa096a086a9b5a674a754908395738073986386726372607270427532987153718271976182314031732153214321a560a64021303210a5b9a086a9b573858675)) = box21945_7_gram6_run32 := by decide +kernel

private theorem box21945_7_gram6_run : box21945_7_gram4_right.bind (run row21945Orientation.signs 64 0xa096a086a9b5a674a754908395738073986386726372607270427532987153718271976182314031732153214321a560a64021303210a5b9a086a9b573858675a974a674a783a573957385739173807394639163a7436572637260726542a3427142614270427532813282714051853182315421732153214321502121303210) = box21945_7_gram6_run32 :=
  run_from_eq row21945Orientation.signs 32 32 0xa096a086a9b5a674a754908395738073986386726372607270427532987153718271976182314031732153214321a560a64021303210a5b9a086a9b573858675a974a674a783a573957385739173807394639163a7436572637260726542a3427142614270427532813282714051853182315421732153214321502121303210 box21945_7_gram6_run0_eq (box21945_7_gram6_run32_eq)

def box21945_7_gram6 : Tree 12 := .close 64 0xa096a086a9b5a674a754908395738073986386726372607270427532987153718271976182314031732153214321a560a64021303210a5b9a086a9b573858675a974a674a783a573957385739173807394639163a7436572637260726542a3427142614270427532813282714051853182315421732153214321502121303210
private theorem box21945_7_gram6_checked : box21945_7_gram6.checkToFrom row21945Orientation.signs (fun _ => false) box21945_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box21945_7_gram6_run (by decide +kernel)

def box21945_7_gram4 : Tree 12 := .split 25 0x8132537182719460213032107164607261427042813282714051542150212130321021303210617271425431432121303210 1 2 (96742560699487) box21945_7_gram5 box21945_7_gram6
private theorem box21945_7_gram4_checked : box21945_7_gram4.checkToFrom row21945Orientation.signs (fun _ => false) box21945_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box21945_7_gram4_run box21945_7_gram4_left_eq box21945_7_gram4_right_eq box21945_7_gram5_checked box21945_7_gram6_checked

def box21945_7_gram0 : Tree 12 := .split 10 0x21303210a264a064706421534381325185312130 1 2 (86925018051160) box21945_7_gram1 box21945_7_gram4
private theorem box21945_7_gram0_checked : box21945_7_gram0.checkToFrom row21945Orientation.signs (fun _ => false) box21945_7_start = true :=
  Tree.checkToFrom_split_eq box21945_7_gram0_run box21945_7_gram0_left_eq box21945_7_gram0_right_eq box21945_7_gram1_checked box21945_7_gram4_checked

def box21945_7 : CoherenceTree 12 := .box box21945_7_gram0

theorem box21945_7_checked : box21945_7.withAngles row21945Pattern row21945Orientation.signs row21945Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21945Pattern) (s := row21945Orientation.signs) (cuts := row21945Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box21945_7_gram0)
    box21945_7_start_eq box21945_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
