module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_15_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram425_left.bind (run row36647Orientation.signs 8 0x43a821a6a46561949154a45242a6a265))).map Grid.toRows)
private def box36647_15_gram426_run0 : Option (Grid 11) := box36647_15_gram426_run0Rows.map Grid.ofRows
private theorem box36647_15_gram426_run0_eq : (box36647_15_gram425_left.bind (run row36647Orientation.signs 8 0x43a821a6a46561949154a45242a6a265)) = box36647_15_gram426_run0 := by decide +kernel

private theorem box36647_15_gram426_run : box36647_15_gram425_left.bind (run row36647Orientation.signs 8 0x43a821a6a46561949154a45242a6a265) = box36647_15_gram426_run0 :=
  box36647_15_gram426_run0_eq

private def box36647_15_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram426_run0 0 0 4 5 (16915968338578) false).map Grid.toRows)
private def box36647_15_gram426_left : Option (Grid 11) := box36647_15_gram426_leftRows.map Grid.ofRows
private theorem box36647_15_gram426_left_eq : splitChild? row36647Orientation.signs box36647_15_gram426_run0 0 0 4 5 (16915968338578) false = box36647_15_gram426_left := by decide +kernel

private def box36647_15_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram426_run0 0 0 4 5 (16915968338578) true).map Grid.toRows)
private def box36647_15_gram426_right : Option (Grid 11) := box36647_15_gram426_rightRows.map Grid.ofRows
private theorem box36647_15_gram426_right_eq : splitChild? row36647Orientation.signs box36647_15_gram426_run0 0 0 4 5 (16915968338578) true = box36647_15_gram426_right := by decide +kernel

private def box36647_15_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram426_left.bind (run row36647Orientation.signs 5 0x86a49154a46560525041))).map Grid.toRows)
private def box36647_15_gram427_run0 : Option (Grid 11) := box36647_15_gram427_run0Rows.map Grid.ofRows
private theorem box36647_15_gram427_run0_eq : (box36647_15_gram426_left.bind (run row36647Orientation.signs 5 0x86a49154a46560525041)) = box36647_15_gram427_run0 := by decide +kernel

private theorem box36647_15_gram427_run : box36647_15_gram426_left.bind (run row36647Orientation.signs 5 0x86a49154a46560525041) = box36647_15_gram427_run0 :=
  box36647_15_gram427_run0_eq

private def box36647_15_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram427_run0 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram427_left : Option (Grid 11) := box36647_15_gram427_leftRows.map Grid.ofRows
private theorem box36647_15_gram427_left_eq : splitChild? row36647Orientation.signs box36647_15_gram427_run0 0 0 4 6 (-188816934543098) false = box36647_15_gram427_left := by decide +kernel

private def box36647_15_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram427_run0 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram427_right : Option (Grid 11) := box36647_15_gram427_rightRows.map Grid.ofRows
private theorem box36647_15_gram427_right_eq : splitChild? row36647Orientation.signs box36647_15_gram427_run0 0 0 4 6 (-188816934543098) true = box36647_15_gram427_right := by decide +kernel

private def box36647_15_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram427_left.bind (run row36647Orientation.signs 8 0xa49853978065986486549254825493827041821085a692a642a6a986958674958165806598648654925482547154a49885a642a6a986958674958654a49885a69864865485a6a9869864865485a6819485648654915485a682a621658694619495646154))).map Grid.toRows)
private def box36647_15_gram428_run0 : Option (Grid 11) := box36647_15_gram428_run0Rows.map Grid.ofRows
private theorem box36647_15_gram428_run0_eq : (box36647_15_gram427_left.bind (run row36647Orientation.signs 8 0xa49853978065986486549254825493827041821085a692a642a6a986958674958165806598648654925482547154a49885a642a6a986958674958654a49885a69864865485a6a9869864865485a6819485648654915485a682a621658694619495646154)) = box36647_15_gram428_run0 := by decide +kernel

private def box36647_15_gram428_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram428_run0.bind (run row36647Orientation.signs 8 0xa49853978065986486549254825493827041821085a692a642a6a986958674958165806598648654925482547154a49885a642a6a986958674958654a49885a69864865485a6a9869864865485a6819485648654))).map Grid.toRows)
private def box36647_15_gram428_run8 : Option (Grid 11) := box36647_15_gram428_run8Rows.map Grid.ofRows
private theorem box36647_15_gram428_run8_eq : (box36647_15_gram428_run0.bind (run row36647Orientation.signs 8 0xa49853978065986486549254825493827041821085a692a642a6a986958674958165806598648654925482547154a49885a642a6a986958674958654a49885a69864865485a6a9869864865485a6819485648654)) = box36647_15_gram428_run8 := by decide +kernel

private def box36647_15_gram428_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram428_run8.bind (run row36647Orientation.signs 8 0xa49853978065986486549254825493827041821085a692a642a6a986958674958165806598648654925482547154a49885a642a6a986958674958654a49885a698648654))).map Grid.toRows)
private def box36647_15_gram428_run16 : Option (Grid 11) := box36647_15_gram428_run16Rows.map Grid.ofRows
private theorem box36647_15_gram428_run16_eq : (box36647_15_gram428_run8.bind (run row36647Orientation.signs 8 0xa49853978065986486549254825493827041821085a692a642a6a986958674958165806598648654925482547154a49885a642a6a986958674958654a49885a698648654)) = box36647_15_gram428_run16 := by decide +kernel

private def box36647_15_gram428_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram428_run16.bind (run row36647Orientation.signs 8 0xa49853978065986486549254825493827041821085a692a642a6a986958674958165806598648654925482547154a49885a642a6))).map Grid.toRows)
private def box36647_15_gram428_run24 : Option (Grid 11) := box36647_15_gram428_run24Rows.map Grid.ofRows
private theorem box36647_15_gram428_run24_eq : (box36647_15_gram428_run16.bind (run row36647Orientation.signs 8 0xa49853978065986486549254825493827041821085a692a642a6a986958674958165806598648654925482547154a49885a642a6)) = box36647_15_gram428_run24 := by decide +kernel

private def box36647_15_gram428_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram428_run24.bind (run row36647Orientation.signs 8 0xa49853978065986486549254825493827041821085a692a642a6a9869586749581658065))).map Grid.toRows)
private def box36647_15_gram428_run32 : Option (Grid 11) := box36647_15_gram428_run32Rows.map Grid.ofRows
private theorem box36647_15_gram428_run32_eq : (box36647_15_gram428_run24.bind (run row36647Orientation.signs 8 0xa49853978065986486549254825493827041821085a692a642a6a9869586749581658065)) = box36647_15_gram428_run32 := by decide +kernel

private def box36647_15_gram428_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram428_run32.bind (run row36647Orientation.signs 8 0xa498539780659864865492548254938270418210))).map Grid.toRows)
private def box36647_15_gram428_run40 : Option (Grid 11) := box36647_15_gram428_run40Rows.map Grid.ofRows
private theorem box36647_15_gram428_run40_eq : (box36647_15_gram428_run32.bind (run row36647Orientation.signs 8 0xa498539780659864865492548254938270418210)) = box36647_15_gram428_run40 := by decide +kernel

private def box36647_15_gram428_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram428_run40.bind (run row36647Orientation.signs 2 0xa4985397))).map Grid.toRows)
private def box36647_15_gram428_run48 : Option (Grid 11) := box36647_15_gram428_run48Rows.map Grid.ofRows
private theorem box36647_15_gram428_run48_eq : (box36647_15_gram428_run40.bind (run row36647Orientation.signs 2 0xa4985397)) = box36647_15_gram428_run48 := by decide +kernel

private theorem box36647_15_gram428_run : box36647_15_gram427_left.bind (run row36647Orientation.signs 50 0xa49853978065986486549254825493827041821085a692a642a6a986958674958165806598648654925482547154a49885a642a6a986958674958654a49885a69864865485a6a9869864865485a6819485648654915485a682a621658694619495646154) = box36647_15_gram428_run48 :=
  run_from_eq row36647Orientation.signs 8 42 0xa49853978065986486549254825493827041821085a692a642a6a986958674958165806598648654925482547154a49885a642a6a986958674958654a49885a69864865485a6a9869864865485a6819485648654915485a682a621658694619495646154 box36647_15_gram428_run0_eq (run_from_eq row36647Orientation.signs 8 34 0xa49853978065986486549254825493827041821085a692a642a6a986958674958165806598648654925482547154a49885a642a6a986958674958654a49885a69864865485a6a9869864865485a6819485648654 box36647_15_gram428_run8_eq (run_from_eq row36647Orientation.signs 8 26 0xa49853978065986486549254825493827041821085a692a642a6a986958674958165806598648654925482547154a49885a642a6a986958674958654a49885a698648654 box36647_15_gram428_run16_eq (run_from_eq row36647Orientation.signs 8 18 0xa49853978065986486549254825493827041821085a692a642a6a986958674958165806598648654925482547154a49885a642a6 box36647_15_gram428_run24_eq (run_from_eq row36647Orientation.signs 8 10 0xa49853978065986486549254825493827041821085a692a642a6a9869586749581658065 box36647_15_gram428_run32_eq (run_from_eq row36647Orientation.signs 8 2 0xa498539780659864865492548254938270418210 box36647_15_gram428_run40_eq (box36647_15_gram428_run48_eq))))))

private def box36647_15_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram428_run48 0 0 5 6 (115145091884018) false).map Grid.toRows)
private def box36647_15_gram428_left : Option (Grid 11) := box36647_15_gram428_leftRows.map Grid.ofRows
private theorem box36647_15_gram428_left_eq : splitChild? row36647Orientation.signs box36647_15_gram428_run48 0 0 5 6 (115145091884018) false = box36647_15_gram428_left := by decide +kernel

private def box36647_15_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram428_run48 0 0 5 6 (115145091884018) true).map Grid.toRows)
private def box36647_15_gram428_right : Option (Grid 11) := box36647_15_gram428_rightRows.map Grid.ofRows
private theorem box36647_15_gram428_right_eq : splitChild? row36647Orientation.signs box36647_15_gram428_run48 0 0 5 6 (115145091884018) true = box36647_15_gram428_right := by decide +kernel

private def box36647_15_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram428_left.bind (run row36647Orientation.signs 8 0x823082a680658654325443828210539785a682a642a621a69586a4869385a465a265a16581658065986495648564865461545061))).map Grid.toRows)
private def box36647_15_gram429_run0 : Option (Grid 11) := box36647_15_gram429_run0Rows.map Grid.ofRows
private theorem box36647_15_gram429_run0_eq : (box36647_15_gram428_left.bind (run row36647Orientation.signs 8 0x823082a680658654325443828210539785a682a642a621a69586a4869385a465a265a16581658065986495648564865461545061)) = box36647_15_gram429_run0 := by decide +kernel

private def box36647_15_gram429_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram429_run0.bind (run row36647Orientation.signs 8 0x823082a680658654325443828210539785a682a642a621a69586a4869385a465a265a165))).map Grid.toRows)
private def box36647_15_gram429_run8 : Option (Grid 11) := box36647_15_gram429_run8Rows.map Grid.ofRows
private theorem box36647_15_gram429_run8_eq : (box36647_15_gram429_run0.bind (run row36647Orientation.signs 8 0x823082a680658654325443828210539785a682a642a621a69586a4869385a465a265a165)) = box36647_15_gram429_run8 := by decide +kernel

private def box36647_15_gram429_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram429_run8.bind (run row36647Orientation.signs 8 0x823082a680658654325443828210539785a682a6))).map Grid.toRows)
private def box36647_15_gram429_run16 : Option (Grid 11) := box36647_15_gram429_run16Rows.map Grid.ofRows
private theorem box36647_15_gram429_run16_eq : (box36647_15_gram429_run8.bind (run row36647Orientation.signs 8 0x823082a680658654325443828210539785a682a6)) = box36647_15_gram429_run16 := by decide +kernel

private def box36647_15_gram429_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram429_run16.bind (run row36647Orientation.signs 2 0x823082a6))).map Grid.toRows)
private def box36647_15_gram429_run24 : Option (Grid 11) := box36647_15_gram429_run24Rows.map Grid.ofRows
private theorem box36647_15_gram429_run24_eq : (box36647_15_gram429_run16.bind (run row36647Orientation.signs 2 0x823082a6)) = box36647_15_gram429_run24 := by decide +kernel

private theorem box36647_15_gram429_run : box36647_15_gram428_left.bind (run row36647Orientation.signs 26 0x823082a680658654325443828210539785a682a642a621a69586a4869385a465a265a16581658065986495648564865461545061) = box36647_15_gram429_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x823082a680658654325443828210539785a682a642a621a69586a4869385a465a265a16581658065986495648564865461545061 box36647_15_gram429_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x823082a680658654325443828210539785a682a642a621a69586a4869385a465a265a165 box36647_15_gram429_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x823082a680658654325443828210539785a682a6 box36647_15_gram429_run16_eq (box36647_15_gram429_run24_eq)))

def box36647_15_gram429 : Tree 11 := .close 26 0x823082a680658654325443828210539785a682a642a621a69586a4869385a465a265a16581658065986495648564865461545061
private theorem box36647_15_gram429_checked : box36647_15_gram429.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram428_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram429_run (by decide +kernel)

private def box36647_15_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram428_right.bind (run row36647Orientation.signs 8 0x812082a6a28581758065819486549154875360528542534232708210539785a642a69586a486508643858165806586547083938260528742506132708210539785a692a682a642a621a67495a465a26581652165806595646154938270625062605232708210))).map Grid.toRows)
private def box36647_15_gram430_run0 : Option (Grid 11) := box36647_15_gram430_run0Rows.map Grid.ofRows
private theorem box36647_15_gram430_run0_eq : (box36647_15_gram428_right.bind (run row36647Orientation.signs 8 0x812082a6a28581758065819486549154875360528542534232708210539785a642a69586a486508643858165806586547083938260528742506132708210539785a692a682a642a621a67495a465a26581652165806595646154938270625062605232708210)) = box36647_15_gram430_run0 := by decide +kernel

private def box36647_15_gram430_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram430_run0.bind (run row36647Orientation.signs 8 0x812082a6a28581758065819486549154875360528542534232708210539785a642a69586a486508643858165806586547083938260528742506132708210539785a692a682a642a621a67495a465a265816521658065))).map Grid.toRows)
private def box36647_15_gram430_run8 : Option (Grid 11) := box36647_15_gram430_run8Rows.map Grid.ofRows
private theorem box36647_15_gram430_run8_eq : (box36647_15_gram430_run0.bind (run row36647Orientation.signs 8 0x812082a6a28581758065819486549154875360528542534232708210539785a642a69586a486508643858165806586547083938260528742506132708210539785a692a682a642a621a67495a465a265816521658065)) = box36647_15_gram430_run8 := by decide +kernel

private def box36647_15_gram430_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram430_run8.bind (run row36647Orientation.signs 8 0x812082a6a28581758065819486549154875360528542534232708210539785a642a69586a486508643858165806586547083938260528742506132708210539785a692a682a6))).map Grid.toRows)
private def box36647_15_gram430_run16 : Option (Grid 11) := box36647_15_gram430_run16Rows.map Grid.ofRows
private theorem box36647_15_gram430_run16_eq : (box36647_15_gram430_run8.bind (run row36647Orientation.signs 8 0x812082a6a28581758065819486549154875360528542534232708210539785a642a69586a486508643858165806586547083938260528742506132708210539785a692a682a6)) = box36647_15_gram430_run16 := by decide +kernel

private def box36647_15_gram430_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram430_run16.bind (run row36647Orientation.signs 8 0x812082a6a28581758065819486549154875360528542534232708210539785a642a69586a48650864385816580658654708393826052))).map Grid.toRows)
private def box36647_15_gram430_run24 : Option (Grid 11) := box36647_15_gram430_run24Rows.map Grid.ofRows
private theorem box36647_15_gram430_run24_eq : (box36647_15_gram430_run16.bind (run row36647Orientation.signs 8 0x812082a6a28581758065819486549154875360528542534232708210539785a642a69586a48650864385816580658654708393826052)) = box36647_15_gram430_run24 := by decide +kernel

private def box36647_15_gram430_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram430_run24.bind (run row36647Orientation.signs 8 0x812082a6a28581758065819486549154875360528542534232708210539785a642a69586a486))).map Grid.toRows)
private def box36647_15_gram430_run32 : Option (Grid 11) := box36647_15_gram430_run32Rows.map Grid.ofRows
private theorem box36647_15_gram430_run32_eq : (box36647_15_gram430_run24.bind (run row36647Orientation.signs 8 0x812082a6a28581758065819486549154875360528542534232708210539785a642a69586a486)) = box36647_15_gram430_run32 := by decide +kernel

private def box36647_15_gram430_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram430_run32.bind (run row36647Orientation.signs 8 0x812082a6a28581758065819486549154875360528542))).map Grid.toRows)
private def box36647_15_gram430_run40 : Option (Grid 11) := box36647_15_gram430_run40Rows.map Grid.ofRows
private theorem box36647_15_gram430_run40_eq : (box36647_15_gram430_run32.bind (run row36647Orientation.signs 8 0x812082a6a28581758065819486549154875360528542)) = box36647_15_gram430_run40 := by decide +kernel

private def box36647_15_gram430_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram430_run40.bind (run row36647Orientation.signs 3 0x812082a6a285))).map Grid.toRows)
private def box36647_15_gram430_run48 : Option (Grid 11) := box36647_15_gram430_run48Rows.map Grid.ofRows
private theorem box36647_15_gram430_run48_eq : (box36647_15_gram430_run40.bind (run row36647Orientation.signs 3 0x812082a6a285)) = box36647_15_gram430_run48 := by decide +kernel

private theorem box36647_15_gram430_run : box36647_15_gram428_right.bind (run row36647Orientation.signs 51 0x812082a6a28581758065819486549154875360528542534232708210539785a642a69586a486508643858165806586547083938260528742506132708210539785a692a682a642a621a67495a465a26581652165806595646154938270625062605232708210) = box36647_15_gram430_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0x812082a6a28581758065819486549154875360528542534232708210539785a642a69586a486508643858165806586547083938260528742506132708210539785a692a682a642a621a67495a465a26581652165806595646154938270625062605232708210 box36647_15_gram430_run0_eq (run_from_eq row36647Orientation.signs 8 35 0x812082a6a28581758065819486549154875360528542534232708210539785a642a69586a486508643858165806586547083938260528742506132708210539785a692a682a642a621a67495a465a265816521658065 box36647_15_gram430_run8_eq (run_from_eq row36647Orientation.signs 8 27 0x812082a6a28581758065819486549154875360528542534232708210539785a642a69586a486508643858165806586547083938260528742506132708210539785a692a682a6 box36647_15_gram430_run16_eq (run_from_eq row36647Orientation.signs 8 19 0x812082a6a28581758065819486549154875360528542534232708210539785a642a69586a48650864385816580658654708393826052 box36647_15_gram430_run24_eq (run_from_eq row36647Orientation.signs 8 11 0x812082a6a28581758065819486549154875360528542534232708210539785a642a69586a486 box36647_15_gram430_run32_eq (run_from_eq row36647Orientation.signs 8 3 0x812082a6a28581758065819486549154875360528542 box36647_15_gram430_run40_eq (box36647_15_gram430_run48_eq))))))

def box36647_15_gram430 : Tree 11 := .close 51 0x812082a6a28581758065819486549154875360528542534232708210539785a642a69586a486508643858165806586547083938260528742506132708210539785a692a682a642a621a67495a465a26581652165806595646154938270625062605232708210
private theorem box36647_15_gram430_checked : box36647_15_gram430.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram428_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram430_run (by decide +kernel)

def box36647_15_gram428 : Tree 11 := .split 50 0xa49853978065986486549254825493827041821085a692a642a6a986958674958165806598648654925482547154a49885a642a6a986958674958654a49885a69864865485a6a9869864865485a6819485648654915485a682a621658694619495646154 5 6 (115145091884018) box36647_15_gram429 box36647_15_gram430
private theorem box36647_15_gram428_checked : box36647_15_gram428.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram427_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram428_run box36647_15_gram428_left_eq box36647_15_gram428_right_eq box36647_15_gram429_checked box36647_15_gram430_checked

private def box36647_15_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram427_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a68194a96486549254915485a642a6619495648564))).map Grid.toRows)
private def box36647_15_gram431_run0 : Option (Grid 11) := box36647_15_gram431_run0Rows.map Grid.ofRows
private theorem box36647_15_gram431_run0_eq : (box36647_15_gram427_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a68194a96486549254915485a642a6619495648564)) = box36647_15_gram431_run0 := by decide +kernel

private def box36647_15_gram431_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram431_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a68194a964))).map Grid.toRows)
private def box36647_15_gram431_run8 : Option (Grid 11) := box36647_15_gram431_run8Rows.map Grid.ofRows
private theorem box36647_15_gram431_run8_eq : (box36647_15_gram431_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a68194a964)) = box36647_15_gram431_run8 := by decide +kernel

private def box36647_15_gram431_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram431_run8.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a6865485a6))).map Grid.toRows)
private def box36647_15_gram431_run16 : Option (Grid 11) := box36647_15_gram431_run16Rows.map Grid.ofRows
private theorem box36647_15_gram431_run16_eq : (box36647_15_gram431_run8.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a6865485a6)) = box36647_15_gram431_run16 := by decide +kernel

private theorem box36647_15_gram431_run : box36647_15_gram427_right.bind (run row36647Orientation.signs 23 0x85a6865485a6865485a6865485a6865485a6865485a6865485a68194a96486549254915485a642a6619495648564) = box36647_15_gram431_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x85a6865485a6865485a6865485a6865485a6865485a6865485a68194a96486549254915485a642a6619495648564 box36647_15_gram431_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x85a6865485a6865485a6865485a6865485a6865485a6865485a68194a964 box36647_15_gram431_run8_eq (box36647_15_gram431_run16_eq))

private def box36647_15_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram431_run16 0 0 5 6 (115145091884018) false).map Grid.toRows)
private def box36647_15_gram431_left : Option (Grid 11) := box36647_15_gram431_leftRows.map Grid.ofRows
private theorem box36647_15_gram431_left_eq : splitChild? row36647Orientation.signs box36647_15_gram431_run16 0 0 5 6 (115145091884018) false = box36647_15_gram431_left := by decide +kernel

private def box36647_15_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram431_run16 0 0 5 6 (115145091884018) true).map Grid.toRows)
private def box36647_15_gram431_right : Option (Grid 11) := box36647_15_gram431_rightRows.map Grid.ofRows
private theorem box36647_15_gram431_right_eq : splitChild? row36647Orientation.signs box36647_15_gram431_run16 0 0 5 6 (115145091884018) true = box36647_15_gram431_right := by decide +kernel

private def box36647_15_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram431_left.bind (run row36647Orientation.signs 8 0x823082a68654325443828210539785a682a6816580658194865491549382821085a682a642a6a465a2658165216580659864956486545061))).map Grid.toRows)
private def box36647_15_gram432_run0 : Option (Grid 11) := box36647_15_gram432_run0Rows.map Grid.ofRows
private theorem box36647_15_gram432_run0_eq : (box36647_15_gram431_left.bind (run row36647Orientation.signs 8 0x823082a68654325443828210539785a682a6816580658194865491549382821085a682a642a6a465a2658165216580659864956486545061)) = box36647_15_gram432_run0 := by decide +kernel

private def box36647_15_gram432_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram432_run0.bind (run row36647Orientation.signs 8 0x823082a68654325443828210539785a682a6816580658194865491549382821085a682a642a6a465))).map Grid.toRows)
private def box36647_15_gram432_run8 : Option (Grid 11) := box36647_15_gram432_run8Rows.map Grid.ofRows
private theorem box36647_15_gram432_run8_eq : (box36647_15_gram432_run0.bind (run row36647Orientation.signs 8 0x823082a68654325443828210539785a682a6816580658194865491549382821085a682a642a6a465)) = box36647_15_gram432_run8 := by decide +kernel

private def box36647_15_gram432_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram432_run8.bind (run row36647Orientation.signs 8 0x823082a68654325443828210539785a682a6816580658194))).map Grid.toRows)
private def box36647_15_gram432_run16 : Option (Grid 11) := box36647_15_gram432_run16Rows.map Grid.ofRows
private theorem box36647_15_gram432_run16_eq : (box36647_15_gram432_run8.bind (run row36647Orientation.signs 8 0x823082a68654325443828210539785a682a6816580658194)) = box36647_15_gram432_run16 := by decide +kernel

private def box36647_15_gram432_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram432_run16.bind (run row36647Orientation.signs 4 0x823082a686543254))).map Grid.toRows)
private def box36647_15_gram432_run24 : Option (Grid 11) := box36647_15_gram432_run24Rows.map Grid.ofRows
private theorem box36647_15_gram432_run24_eq : (box36647_15_gram432_run16.bind (run row36647Orientation.signs 4 0x823082a686543254)) = box36647_15_gram432_run24 := by decide +kernel

private theorem box36647_15_gram432_run : box36647_15_gram431_left.bind (run row36647Orientation.signs 28 0x823082a68654325443828210539785a682a6816580658194865491549382821085a682a642a6a465a2658165216580659864956486545061) = box36647_15_gram432_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x823082a68654325443828210539785a682a6816580658194865491549382821085a682a642a6a465a2658165216580659864956486545061 box36647_15_gram432_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x823082a68654325443828210539785a682a6816580658194865491549382821085a682a642a6a465 box36647_15_gram432_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x823082a68654325443828210539785a682a6816580658194 box36647_15_gram432_run16_eq (box36647_15_gram432_run24_eq)))

def box36647_15_gram432 : Tree 11 := .close 28 0x823082a68654325443828210539785a682a6816580658194865491549382821085a682a642a6a465a2658165216580659864956486545061
private theorem box36647_15_gram432_checked : box36647_15_gram432.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram431_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram432_run (by decide +kernel)

private def box36647_15_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram431_right.bind (run row36647Orientation.signs 8 0x812082a6807686a57685817581547154857387535342327087208210539785a682a643858165806553748654708393824382874232708210539785a682a6816580659864865492547254708393828742806150613270821085a692a682a67495a26542658165216580659864956486546154706250626052))).map Grid.toRows)
private def box36647_15_gram433_run0 : Option (Grid 11) := box36647_15_gram433_run0Rows.map Grid.ofRows
private theorem box36647_15_gram433_run0_eq : (box36647_15_gram431_right.bind (run row36647Orientation.signs 8 0x812082a6807686a57685817581547154857387535342327087208210539785a682a643858165806553748654708393824382874232708210539785a682a6816580659864865492547254708393828742806150613270821085a692a682a67495a26542658165216580659864956486546154706250626052)) = box36647_15_gram433_run0 := by decide +kernel

private def box36647_15_gram433_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram433_run0.bind (run row36647Orientation.signs 8 0x812082a6807686a57685817581547154857387535342327087208210539785a682a643858165806553748654708393824382874232708210539785a682a6816580659864865492547254708393828742806150613270821085a692a682a67495a265426581652165))).map Grid.toRows)
private def box36647_15_gram433_run8 : Option (Grid 11) := box36647_15_gram433_run8Rows.map Grid.ofRows
private theorem box36647_15_gram433_run8_eq : (box36647_15_gram433_run0.bind (run row36647Orientation.signs 8 0x812082a6807686a57685817581547154857387535342327087208210539785a682a643858165806553748654708393824382874232708210539785a682a6816580659864865492547254708393828742806150613270821085a692a682a67495a265426581652165)) = box36647_15_gram433_run8 := by decide +kernel

private def box36647_15_gram433_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram433_run8.bind (run row36647Orientation.signs 8 0x812082a6807686a57685817581547154857387535342327087208210539785a682a643858165806553748654708393824382874232708210539785a682a68165806598648654925472547083938287428061506132708210))).map Grid.toRows)
private def box36647_15_gram433_run16 : Option (Grid 11) := box36647_15_gram433_run16Rows.map Grid.ofRows
private theorem box36647_15_gram433_run16_eq : (box36647_15_gram433_run8.bind (run row36647Orientation.signs 8 0x812082a6807686a57685817581547154857387535342327087208210539785a682a643858165806553748654708393824382874232708210539785a682a68165806598648654925472547083938287428061506132708210)) = box36647_15_gram433_run16 := by decide +kernel

private def box36647_15_gram433_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram433_run16.bind (run row36647Orientation.signs 8 0x812082a6807686a57685817581547154857387535342327087208210539785a682a643858165806553748654708393824382874232708210539785a682a681658065986486549254))).map Grid.toRows)
private def box36647_15_gram433_run24 : Option (Grid 11) := box36647_15_gram433_run24Rows.map Grid.ofRows
private theorem box36647_15_gram433_run24_eq : (box36647_15_gram433_run16.bind (run row36647Orientation.signs 8 0x812082a6807686a57685817581547154857387535342327087208210539785a682a643858165806553748654708393824382874232708210539785a682a681658065986486549254)) = box36647_15_gram433_run24 := by decide +kernel

private def box36647_15_gram433_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram433_run24.bind (run row36647Orientation.signs 8 0x812082a6807686a57685817581547154857387535342327087208210539785a682a643858165806553748654708393824382874232708210))).map Grid.toRows)
private def box36647_15_gram433_run32 : Option (Grid 11) := box36647_15_gram433_run32Rows.map Grid.ofRows
private theorem box36647_15_gram433_run32_eq : (box36647_15_gram433_run24.bind (run row36647Orientation.signs 8 0x812082a6807686a57685817581547154857387535342327087208210539785a682a643858165806553748654708393824382874232708210)) = box36647_15_gram433_run32 := by decide +kernel

private def box36647_15_gram433_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram433_run32.bind (run row36647Orientation.signs 8 0x812082a6807686a57685817581547154857387535342327087208210539785a682a6438581658065))).map Grid.toRows)
private def box36647_15_gram433_run40 : Option (Grid 11) := box36647_15_gram433_run40Rows.map Grid.ofRows
private theorem box36647_15_gram433_run40_eq : (box36647_15_gram433_run32.bind (run row36647Orientation.signs 8 0x812082a6807686a57685817581547154857387535342327087208210539785a682a6438581658065)) = box36647_15_gram433_run40 := by decide +kernel

private def box36647_15_gram433_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram433_run40.bind (run row36647Orientation.signs 8 0x812082a6807686a576858175815471548573875353423270))).map Grid.toRows)
private def box36647_15_gram433_run48 : Option (Grid 11) := box36647_15_gram433_run48Rows.map Grid.ofRows
private theorem box36647_15_gram433_run48_eq : (box36647_15_gram433_run40.bind (run row36647Orientation.signs 8 0x812082a6807686a576858175815471548573875353423270)) = box36647_15_gram433_run48 := by decide +kernel

private def box36647_15_gram433_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram433_run48.bind (run row36647Orientation.signs 4 0x812082a6807686a5))).map Grid.toRows)
private def box36647_15_gram433_run56 : Option (Grid 11) := box36647_15_gram433_run56Rows.map Grid.ofRows
private theorem box36647_15_gram433_run56_eq : (box36647_15_gram433_run48.bind (run row36647Orientation.signs 4 0x812082a6807686a5)) = box36647_15_gram433_run56 := by decide +kernel

private theorem box36647_15_gram433_run : box36647_15_gram431_right.bind (run row36647Orientation.signs 60 0x812082a6807686a57685817581547154857387535342327087208210539785a682a643858165806553748654708393824382874232708210539785a682a6816580659864865492547254708393828742806150613270821085a692a682a67495a26542658165216580659864956486546154706250626052) = box36647_15_gram433_run56 :=
  run_from_eq row36647Orientation.signs 8 52 0x812082a6807686a57685817581547154857387535342327087208210539785a682a643858165806553748654708393824382874232708210539785a682a6816580659864865492547254708393828742806150613270821085a692a682a67495a26542658165216580659864956486546154706250626052 box36647_15_gram433_run0_eq (run_from_eq row36647Orientation.signs 8 44 0x812082a6807686a57685817581547154857387535342327087208210539785a682a643858165806553748654708393824382874232708210539785a682a6816580659864865492547254708393828742806150613270821085a692a682a67495a265426581652165 box36647_15_gram433_run8_eq (run_from_eq row36647Orientation.signs 8 36 0x812082a6807686a57685817581547154857387535342327087208210539785a682a643858165806553748654708393824382874232708210539785a682a68165806598648654925472547083938287428061506132708210 box36647_15_gram433_run16_eq (run_from_eq row36647Orientation.signs 8 28 0x812082a6807686a57685817581547154857387535342327087208210539785a682a643858165806553748654708393824382874232708210539785a682a681658065986486549254 box36647_15_gram433_run24_eq (run_from_eq row36647Orientation.signs 8 20 0x812082a6807686a57685817581547154857387535342327087208210539785a682a643858165806553748654708393824382874232708210 box36647_15_gram433_run32_eq (run_from_eq row36647Orientation.signs 8 12 0x812082a6807686a57685817581547154857387535342327087208210539785a682a6438581658065 box36647_15_gram433_run40_eq (run_from_eq row36647Orientation.signs 8 4 0x812082a6807686a576858175815471548573875353423270 box36647_15_gram433_run48_eq (box36647_15_gram433_run56_eq)))))))

def box36647_15_gram433 : Tree 11 := .close 60 0x812082a6807686a57685817581547154857387535342327087208210539785a682a643858165806553748654708393824382874232708210539785a682a6816580659864865492547254708393828742806150613270821085a692a682a67495a26542658165216580659864956486546154706250626052
private theorem box36647_15_gram433_checked : box36647_15_gram433.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram431_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram433_run (by decide +kernel)

def box36647_15_gram431 : Tree 11 := .split 23 0x85a6865485a6865485a6865485a6865485a6865485a6865485a68194a96486549254915485a642a6619495648564 5 6 (115145091884018) box36647_15_gram432 box36647_15_gram433
private theorem box36647_15_gram431_checked : box36647_15_gram431.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram427_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram431_run box36647_15_gram431_left_eq box36647_15_gram431_right_eq box36647_15_gram432_checked box36647_15_gram433_checked

def box36647_15_gram427 : Tree 11 := .split 5 0x86a49154a46560525041 4 6 (-188816934543098) box36647_15_gram428 box36647_15_gram431
private theorem box36647_15_gram427_checked : box36647_15_gram427.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram426_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram427_run box36647_15_gram427_left_eq box36647_15_gram427_right_eq box36647_15_gram428_checked box36647_15_gram431_checked

private def box36647_15_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram426_right.bind (run row36647Orientation.signs 2 0x91549564))).map Grid.toRows)
private def box36647_15_gram434_run0 : Option (Grid 11) := box36647_15_gram434_run0Rows.map Grid.ofRows
private theorem box36647_15_gram434_run0_eq : (box36647_15_gram426_right.bind (run row36647Orientation.signs 2 0x91549564)) = box36647_15_gram434_run0 := by decide +kernel

private theorem box36647_15_gram434_run : box36647_15_gram426_right.bind (run row36647Orientation.signs 2 0x91549564) = box36647_15_gram434_run0 :=
  box36647_15_gram434_run0_eq

private def box36647_15_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram434_run0 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram434_left : Option (Grid 11) := box36647_15_gram434_leftRows.map Grid.ofRows
private theorem box36647_15_gram434_left_eq : splitChild? row36647Orientation.signs box36647_15_gram434_run0 0 0 4 6 (-188816934543098) false = box36647_15_gram434_left := by decide +kernel

private def box36647_15_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram434_run0 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram434_right : Option (Grid 11) := box36647_15_gram434_rightRows.map Grid.ofRows
private theorem box36647_15_gram434_right_eq : splitChild? row36647Orientation.signs box36647_15_gram434_run0 0 0 4 6 (-188816934543098) true = box36647_15_gram434_right := by decide +kernel

private def box36647_15_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram434_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68694))).map Grid.toRows)
private def box36647_15_gram435_run0 : Option (Grid 11) := box36647_15_gram435_run0Rows.map Grid.ofRows
private theorem box36647_15_gram435_run0_eq : (box36647_15_gram434_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68694)) = box36647_15_gram435_run0 := by decide +kernel

private def box36647_15_gram435_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram435_run0.bind (run row36647Orientation.signs 2 0x85a68654))).map Grid.toRows)
private def box36647_15_gram435_run8 : Option (Grid 11) := box36647_15_gram435_run8Rows.map Grid.ofRows
private theorem box36647_15_gram435_run8_eq : (box36647_15_gram435_run0.bind (run row36647Orientation.signs 2 0x85a68654)) = box36647_15_gram435_run8 := by decide +kernel

private theorem box36647_15_gram435_run : box36647_15_gram434_left.bind (run row36647Orientation.signs 10 0x85a6865485a6865485a6865485a6865485a68694) = box36647_15_gram435_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x85a6865485a6865485a6865485a6865485a68694 box36647_15_gram435_run0_eq (box36647_15_gram435_run8_eq)

private def box36647_15_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram435_run8 0 0 5 6 (115145091884018) false).map Grid.toRows)
private def box36647_15_gram435_left : Option (Grid 11) := box36647_15_gram435_leftRows.map Grid.ofRows
private theorem box36647_15_gram435_left_eq : splitChild? row36647Orientation.signs box36647_15_gram435_run8 0 0 5 6 (115145091884018) false = box36647_15_gram435_left := by decide +kernel

private def box36647_15_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram435_run8 0 0 5 6 (115145091884018) true).map Grid.toRows)
private def box36647_15_gram435_right : Option (Grid 11) := box36647_15_gram435_rightRows.map Grid.ofRows
private theorem box36647_15_gram435_right_eq : splitChild? row36647Orientation.signs box36647_15_gram435_run8 0 0 5 6 (115145091884018) true = box36647_15_gram435_right := by decide +kernel

private def box36647_15_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram435_left.bind (run row36647Orientation.signs 8 0x823082a6865432543270539785a642a693854385986486547083a498539785a6a98695868065986487548654938260525061502185a692a682a6a98698648654925485a642a67495a465a26521659564856486546154))).map Grid.toRows)
private def box36647_15_gram436_run0 : Option (Grid 11) := box36647_15_gram436_run0Rows.map Grid.ofRows
private theorem box36647_15_gram436_run0_eq : (box36647_15_gram435_left.bind (run row36647Orientation.signs 8 0x823082a6865432543270539785a642a693854385986486547083a498539785a6a98695868065986487548654938260525061502185a692a682a6a98698648654925485a642a67495a465a26521659564856486546154)) = box36647_15_gram436_run0 := by decide +kernel

private def box36647_15_gram436_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram436_run0.bind (run row36647Orientation.signs 8 0x823082a6865432543270539785a642a693854385986486547083a498539785a6a98695868065986487548654938260525061502185a692a682a6a98698648654925485a642a6))).map Grid.toRows)
private def box36647_15_gram436_run8 : Option (Grid 11) := box36647_15_gram436_run8Rows.map Grid.ofRows
private theorem box36647_15_gram436_run8_eq : (box36647_15_gram436_run0.bind (run row36647Orientation.signs 8 0x823082a6865432543270539785a642a693854385986486547083a498539785a6a98695868065986487548654938260525061502185a692a682a6a98698648654925485a642a6)) = box36647_15_gram436_run8 := by decide +kernel

private def box36647_15_gram436_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram436_run8.bind (run row36647Orientation.signs 8 0x823082a6865432543270539785a642a693854385986486547083a498539785a6a98695868065986487548654938260525061502185a6))).map Grid.toRows)
private def box36647_15_gram436_run16 : Option (Grid 11) := box36647_15_gram436_run16Rows.map Grid.ofRows
private theorem box36647_15_gram436_run16_eq : (box36647_15_gram436_run8.bind (run row36647Orientation.signs 8 0x823082a6865432543270539785a642a693854385986486547083a498539785a6a98695868065986487548654938260525061502185a6)) = box36647_15_gram436_run16 := by decide +kernel

private def box36647_15_gram436_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram436_run16.bind (run row36647Orientation.signs 8 0x823082a6865432543270539785a642a693854385986486547083a498539785a6a98695868065))).map Grid.toRows)
private def box36647_15_gram436_run24 : Option (Grid 11) := box36647_15_gram436_run24Rows.map Grid.ofRows
private theorem box36647_15_gram436_run24_eq : (box36647_15_gram436_run16.bind (run row36647Orientation.signs 8 0x823082a6865432543270539785a642a693854385986486547083a498539785a6a98695868065)) = box36647_15_gram436_run24 := by decide +kernel

private def box36647_15_gram436_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram436_run24.bind (run row36647Orientation.signs 8 0x823082a6865432543270539785a642a6938543859864))).map Grid.toRows)
private def box36647_15_gram436_run32 : Option (Grid 11) := box36647_15_gram436_run32Rows.map Grid.ofRows
private theorem box36647_15_gram436_run32_eq : (box36647_15_gram436_run24.bind (run row36647Orientation.signs 8 0x823082a6865432543270539785a642a6938543859864)) = box36647_15_gram436_run32 := by decide +kernel

private def box36647_15_gram436_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram436_run32.bind (run row36647Orientation.signs 3 0x823082a68654))).map Grid.toRows)
private def box36647_15_gram436_run40 : Option (Grid 11) := box36647_15_gram436_run40Rows.map Grid.ofRows
private theorem box36647_15_gram436_run40_eq : (box36647_15_gram436_run32.bind (run row36647Orientation.signs 3 0x823082a68654)) = box36647_15_gram436_run40 := by decide +kernel

private theorem box36647_15_gram436_run : box36647_15_gram435_left.bind (run row36647Orientation.signs 43 0x823082a6865432543270539785a642a693854385986486547083a498539785a6a98695868065986487548654938260525061502185a692a682a6a98698648654925485a642a67495a465a26521659564856486546154) = box36647_15_gram436_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x823082a6865432543270539785a642a693854385986486547083a498539785a6a98695868065986487548654938260525061502185a692a682a6a98698648654925485a642a67495a465a26521659564856486546154 box36647_15_gram436_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x823082a6865432543270539785a642a693854385986486547083a498539785a6a98695868065986487548654938260525061502185a692a682a6a98698648654925485a642a6 box36647_15_gram436_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x823082a6865432543270539785a642a693854385986486547083a498539785a6a98695868065986487548654938260525061502185a6 box36647_15_gram436_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x823082a6865432543270539785a642a693854385986486547083a498539785a6a98695868065 box36647_15_gram436_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x823082a6865432543270539785a642a6938543859864 box36647_15_gram436_run32_eq (box36647_15_gram436_run40_eq)))))

def box36647_15_gram436 : Tree 11 := .close 43 0x823082a6865432543270539785a642a693854385986486547083a498539785a6a98695868065986487548654938260525061502185a692a682a6a98698648654925485a642a67495a465a26521659564856486546154
private theorem box36647_15_gram436_checked : box36647_15_gram436.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram435_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram436_run (by decide +kernel)

private def box36647_15_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram435_right.bind (run row36647Orientation.signs 8 0x85a6865460525061502185a621658654615485a6619486549154a052506185a6a265426595646154))).map Grid.toRows)
private def box36647_15_gram437_run0 : Option (Grid 11) := box36647_15_gram437_run0Rows.map Grid.ofRows
private theorem box36647_15_gram437_run0_eq : (box36647_15_gram435_right.bind (run row36647Orientation.signs 8 0x85a6865460525061502185a621658654615485a6619486549154a052506185a6a265426595646154)) = box36647_15_gram437_run0 := by decide +kernel

private def box36647_15_gram437_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram437_run0.bind (run row36647Orientation.signs 8 0x85a6865460525061502185a621658654615485a661948654))).map Grid.toRows)
private def box36647_15_gram437_run8 : Option (Grid 11) := box36647_15_gram437_run8Rows.map Grid.ofRows
private theorem box36647_15_gram437_run8_eq : (box36647_15_gram437_run0.bind (run row36647Orientation.signs 8 0x85a6865460525061502185a621658654615485a661948654)) = box36647_15_gram437_run8 := by decide +kernel

private def box36647_15_gram437_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram437_run8.bind (run row36647Orientation.signs 4 0x85a6865460525061))).map Grid.toRows)
private def box36647_15_gram437_run16 : Option (Grid 11) := box36647_15_gram437_run16Rows.map Grid.ofRows
private theorem box36647_15_gram437_run16_eq : (box36647_15_gram437_run8.bind (run row36647Orientation.signs 4 0x85a6865460525061)) = box36647_15_gram437_run16 := by decide +kernel

private theorem box36647_15_gram437_run : box36647_15_gram435_right.bind (run row36647Orientation.signs 20 0x85a6865460525061502185a621658654615485a6619486549154a052506185a6a265426595646154) = box36647_15_gram437_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x85a6865460525061502185a621658654615485a6619486549154a052506185a6a265426595646154 box36647_15_gram437_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x85a6865460525061502185a621658654615485a661948654 box36647_15_gram437_run8_eq (box36647_15_gram437_run16_eq))

private def box36647_15_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram437_run16 0 0 4 5 (23055288560168) false).map Grid.toRows)
private def box36647_15_gram437_left : Option (Grid 11) := box36647_15_gram437_leftRows.map Grid.ofRows
private theorem box36647_15_gram437_left_eq : splitChild? row36647Orientation.signs box36647_15_gram437_run16 0 0 4 5 (23055288560168) false = box36647_15_gram437_left := by decide +kernel

private def box36647_15_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram437_run16 0 0 4 5 (23055288560168) true).map Grid.toRows)
private def box36647_15_gram437_right : Option (Grid 11) := box36647_15_gram437_rightRows.map Grid.ofRows
private theorem box36647_15_gram437_right_eq : splitChild? row36647Orientation.signs box36647_15_gram437_run16 0 0 4 5 (23055288560168) true = box36647_15_gram437_right := by decide +kernel

private def box36647_15_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram437_left.bind (run row36647Orientation.signs 8 0x21a02180a120a210a098a9869085a065a984508498548654215480546052504290a14081506140519041a02150218120821085a682a621a6a986a4654265a16581658065819498649564856486549154615421544051))).map Grid.toRows)
private def box36647_15_gram438_run0 : Option (Grid 11) := box36647_15_gram438_run0Rows.map Grid.ofRows
private theorem box36647_15_gram438_run0_eq : (box36647_15_gram437_left.bind (run row36647Orientation.signs 8 0x21a02180a120a210a098a9869085a065a984508498548654215480546052504290a14081506140519041a02150218120821085a682a621a6a986a4654265a16581658065819498649564856486549154615421544051)) = box36647_15_gram438_run0 := by decide +kernel

private def box36647_15_gram438_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram438_run0.bind (run row36647Orientation.signs 8 0x21a02180a120a210a098a9869085a065a984508498548654215480546052504290a14081506140519041a02150218120821085a682a621a6a986a4654265a165816580658194))).map Grid.toRows)
private def box36647_15_gram438_run8 : Option (Grid 11) := box36647_15_gram438_run8Rows.map Grid.ofRows
private theorem box36647_15_gram438_run8_eq : (box36647_15_gram438_run0.bind (run row36647Orientation.signs 8 0x21a02180a120a210a098a9869085a065a984508498548654215480546052504290a14081506140519041a02150218120821085a682a621a6a986a4654265a165816580658194)) = box36647_15_gram438_run8 := by decide +kernel

private def box36647_15_gram438_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram438_run8.bind (run row36647Orientation.signs 8 0x21a02180a120a210a098a9869085a065a984508498548654215480546052504290a14081506140519041a02150218120821085a682a6))).map Grid.toRows)
private def box36647_15_gram438_run16 : Option (Grid 11) := box36647_15_gram438_run16Rows.map Grid.ofRows
private theorem box36647_15_gram438_run16_eq : (box36647_15_gram438_run8.bind (run row36647Orientation.signs 8 0x21a02180a120a210a098a9869085a065a984508498548654215480546052504290a14081506140519041a02150218120821085a682a6)) = box36647_15_gram438_run16 := by decide +kernel

private def box36647_15_gram438_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram438_run16.bind (run row36647Orientation.signs 8 0x21a02180a120a210a098a9869085a065a984508498548654215480546052504290a140815061))).map Grid.toRows)
private def box36647_15_gram438_run24 : Option (Grid 11) := box36647_15_gram438_run24Rows.map Grid.ofRows
private theorem box36647_15_gram438_run24_eq : (box36647_15_gram438_run16.bind (run row36647Orientation.signs 8 0x21a02180a120a210a098a9869085a065a984508498548654215480546052504290a140815061)) = box36647_15_gram438_run24 := by decide +kernel

private def box36647_15_gram438_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram438_run24.bind (run row36647Orientation.signs 8 0x21a02180a120a210a098a9869085a065a98450849854))).map Grid.toRows)
private def box36647_15_gram438_run32 : Option (Grid 11) := box36647_15_gram438_run32Rows.map Grid.ofRows
private theorem box36647_15_gram438_run32_eq : (box36647_15_gram438_run24.bind (run row36647Orientation.signs 8 0x21a02180a120a210a098a9869085a065a98450849854)) = box36647_15_gram438_run32 := by decide +kernel

private def box36647_15_gram438_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram438_run32.bind (run row36647Orientation.signs 3 0x21a02180a120))).map Grid.toRows)
private def box36647_15_gram438_run40 : Option (Grid 11) := box36647_15_gram438_run40Rows.map Grid.ofRows
private theorem box36647_15_gram438_run40_eq : (box36647_15_gram438_run32.bind (run row36647Orientation.signs 3 0x21a02180a120)) = box36647_15_gram438_run40 := by decide +kernel

private theorem box36647_15_gram438_run : box36647_15_gram437_left.bind (run row36647Orientation.signs 43 0x21a02180a120a210a098a9869085a065a984508498548654215480546052504290a14081506140519041a02150218120821085a682a621a6a986a4654265a16581658065819498649564856486549154615421544051) = box36647_15_gram438_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x21a02180a120a210a098a9869085a065a984508498548654215480546052504290a14081506140519041a02150218120821085a682a621a6a986a4654265a16581658065819498649564856486549154615421544051 box36647_15_gram438_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x21a02180a120a210a098a9869085a065a984508498548654215480546052504290a14081506140519041a02150218120821085a682a621a6a986a4654265a165816580658194 box36647_15_gram438_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x21a02180a120a210a098a9869085a065a984508498548654215480546052504290a14081506140519041a02150218120821085a682a6 box36647_15_gram438_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x21a02180a120a210a098a9869085a065a984508498548654215480546052504290a140815061 box36647_15_gram438_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x21a02180a120a210a098a9869085a065a98450849854 box36647_15_gram438_run32_eq (box36647_15_gram438_run40_eq)))))

def box36647_15_gram438 : Tree 11 := .close 43 0x21a02180a120a210a098a9869085a065a984508498548654215480546052504290a14081506140519041a02150218120821085a682a621a6a986a4654265a16581658065819498649564856486549154615421544051
private theorem box36647_15_gram438_checked : box36647_15_gram438.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram437_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram438_run (by decide +kernel)

private def box36647_15_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram437_right.bind (run row36647Orientation.signs 8 0x4085406550845082605240528542504240818041812082105084408180418120821082a68065819486549154605250614051502185a6426581652165956486546154))).map Grid.toRows)
private def box36647_15_gram439_run0 : Option (Grid 11) := box36647_15_gram439_run0Rows.map Grid.ofRows
private theorem box36647_15_gram439_run0_eq : (box36647_15_gram437_right.bind (run row36647Orientation.signs 8 0x4085406550845082605240528542504240818041812082105084408180418120821082a68065819486549154605250614051502185a6426581652165956486546154)) = box36647_15_gram439_run0 := by decide +kernel

private def box36647_15_gram439_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram439_run0.bind (run row36647Orientation.signs 8 0x4085406550845082605240528542504240818041812082105084408180418120821082a68065819486549154605250614051))).map Grid.toRows)
private def box36647_15_gram439_run8 : Option (Grid 11) := box36647_15_gram439_run8Rows.map Grid.ofRows
private theorem box36647_15_gram439_run8_eq : (box36647_15_gram439_run0.bind (run row36647Orientation.signs 8 0x4085406550845082605240528542504240818041812082105084408180418120821082a68065819486549154605250614051)) = box36647_15_gram439_run8 := by decide +kernel

private def box36647_15_gram439_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram439_run8.bind (run row36647Orientation.signs 8 0x40854065508450826052405285425042408180418120821050844081804181208210))).map Grid.toRows)
private def box36647_15_gram439_run16 : Option (Grid 11) := box36647_15_gram439_run16Rows.map Grid.ofRows
private theorem box36647_15_gram439_run16_eq : (box36647_15_gram439_run8.bind (run row36647Orientation.signs 8 0x40854065508450826052405285425042408180418120821050844081804181208210)) = box36647_15_gram439_run16 := by decide +kernel

private def box36647_15_gram439_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram439_run16.bind (run row36647Orientation.signs 8 0x408540655084508260524052854250424081))).map Grid.toRows)
private def box36647_15_gram439_run24 : Option (Grid 11) := box36647_15_gram439_run24Rows.map Grid.ofRows
private theorem box36647_15_gram439_run24_eq : (box36647_15_gram439_run16.bind (run row36647Orientation.signs 8 0x408540655084508260524052854250424081)) = box36647_15_gram439_run24 := by decide +kernel

private def box36647_15_gram439_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram439_run24.bind (run row36647Orientation.signs 1 0x4085))).map Grid.toRows)
private def box36647_15_gram439_run32 : Option (Grid 11) := box36647_15_gram439_run32Rows.map Grid.ofRows
private theorem box36647_15_gram439_run32_eq : (box36647_15_gram439_run24.bind (run row36647Orientation.signs 1 0x4085)) = box36647_15_gram439_run32 := by decide +kernel

private theorem box36647_15_gram439_run : box36647_15_gram437_right.bind (run row36647Orientation.signs 33 0x4085406550845082605240528542504240818041812082105084408180418120821082a68065819486549154605250614051502185a6426581652165956486546154) = box36647_15_gram439_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x4085406550845082605240528542504240818041812082105084408180418120821082a68065819486549154605250614051502185a6426581652165956486546154 box36647_15_gram439_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x4085406550845082605240528542504240818041812082105084408180418120821082a68065819486549154605250614051 box36647_15_gram439_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x40854065508450826052405285425042408180418120821050844081804181208210 box36647_15_gram439_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x408540655084508260524052854250424081 box36647_15_gram439_run24_eq (box36647_15_gram439_run32_eq))))

def box36647_15_gram439 : Tree 11 := .close 33 0x4085406550845082605240528542504240818041812082105084408180418120821082a68065819486549154605250614051502185a6426581652165956486546154
private theorem box36647_15_gram439_checked : box36647_15_gram439.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram437_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram439_run (by decide +kernel)

def box36647_15_gram437 : Tree 11 := .split 20 0x85a6865460525061502185a621658654615485a6619486549154a052506185a6a265426595646154 4 5 (23055288560168) box36647_15_gram438 box36647_15_gram439
private theorem box36647_15_gram437_checked : box36647_15_gram437.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram435_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram437_run box36647_15_gram437_left_eq box36647_15_gram437_right_eq box36647_15_gram438_checked box36647_15_gram439_checked

def box36647_15_gram435 : Tree 11 := .split 10 0x85a6865485a6865485a6865485a6865485a68694 5 6 (115145091884018) box36647_15_gram436 box36647_15_gram437
private theorem box36647_15_gram435_checked : box36647_15_gram435.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram434_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram435_run box36647_15_gram435_left_eq box36647_15_gram435_right_eq box36647_15_gram436_checked box36647_15_gram437_checked

private def box36647_15_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram434_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a62165615486a46194))).map Grid.toRows)
private def box36647_15_gram440_run0 : Option (Grid 11) := box36647_15_gram440_run0Rows.map Grid.ofRows
private theorem box36647_15_gram440_run0_eq : (box36647_15_gram434_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a62165615486a46194)) = box36647_15_gram440_run0 := by decide +kernel

private def box36647_15_gram440_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram440_run0.bind (run row36647Orientation.signs 3 0x85a6865485a6))).map Grid.toRows)
private def box36647_15_gram440_run8 : Option (Grid 11) := box36647_15_gram440_run8Rows.map Grid.ofRows
private theorem box36647_15_gram440_run8_eq : (box36647_15_gram440_run0.bind (run row36647Orientation.signs 3 0x85a6865485a6)) = box36647_15_gram440_run8 := by decide +kernel

private theorem box36647_15_gram440_run : box36647_15_gram434_right.bind (run row36647Orientation.signs 11 0x85a6865485a6865485a6865485a62165615486a46194) = box36647_15_gram440_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x85a6865485a6865485a6865485a62165615486a46194 box36647_15_gram440_run0_eq (box36647_15_gram440_run8_eq)

private def box36647_15_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram440_run8 0 0 5 6 (115145091884018) false).map Grid.toRows)
private def box36647_15_gram440_left : Option (Grid 11) := box36647_15_gram440_leftRows.map Grid.ofRows
private theorem box36647_15_gram440_left_eq : splitChild? row36647Orientation.signs box36647_15_gram440_run8 0 0 5 6 (115145091884018) false = box36647_15_gram440_left := by decide +kernel

private def box36647_15_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram440_run8 0 0 5 6 (115145091884018) true).map Grid.toRows)
private def box36647_15_gram440_right : Option (Grid 11) := box36647_15_gram440_rightRows.map Grid.ofRows
private theorem box36647_15_gram440_right_eq : splitChild? row36647Orientation.signs box36647_15_gram440_run8 0 0 5 6 (115145091884018) true = box36647_15_gram440_right := by decide +kernel

private def box36647_15_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram440_left.bind (run row36647Orientation.signs 8 0x823082a686a53254438280728542823053979354325453424385539785a6865493823270821085a682a68165806598648654708385a68065875486546052506185a692a68194a96486549254725491546052502185a67495a465a2654265216595648564865461546152))).map Grid.toRows)
private def box36647_15_gram441_run0 : Option (Grid 11) := box36647_15_gram441_run0Rows.map Grid.ofRows
private theorem box36647_15_gram441_run0_eq : (box36647_15_gram440_left.bind (run row36647Orientation.signs 8 0x823082a686a53254438280728542823053979354325453424385539785a6865493823270821085a682a68165806598648654708385a68065875486546052506185a692a68194a96486549254725491546052502185a67495a465a2654265216595648564865461546152)) = box36647_15_gram441_run0 := by decide +kernel

private def box36647_15_gram441_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram441_run0.bind (run row36647Orientation.signs 8 0x823082a686a53254438280728542823053979354325453424385539785a6865493823270821085a682a68165806598648654708385a68065875486546052506185a692a68194a96486549254725491546052502185a67495a465))).map Grid.toRows)
private def box36647_15_gram441_run8 : Option (Grid 11) := box36647_15_gram441_run8Rows.map Grid.ofRows
private theorem box36647_15_gram441_run8_eq : (box36647_15_gram441_run0.bind (run row36647Orientation.signs 8 0x823082a686a53254438280728542823053979354325453424385539785a6865493823270821085a682a68165806598648654708385a68065875486546052506185a692a68194a96486549254725491546052502185a67495a465)) = box36647_15_gram441_run8 := by decide +kernel

private def box36647_15_gram441_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram441_run8.bind (run row36647Orientation.signs 8 0x823082a686a53254438280728542823053979354325453424385539785a6865493823270821085a682a68165806598648654708385a68065875486546052506185a692a68194a9648654))).map Grid.toRows)
private def box36647_15_gram441_run16 : Option (Grid 11) := box36647_15_gram441_run16Rows.map Grid.ofRows
private theorem box36647_15_gram441_run16_eq : (box36647_15_gram441_run8.bind (run row36647Orientation.signs 8 0x823082a686a53254438280728542823053979354325453424385539785a6865493823270821085a682a68165806598648654708385a68065875486546052506185a692a68194a9648654)) = box36647_15_gram441_run16 := by decide +kernel

private def box36647_15_gram441_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram441_run16.bind (run row36647Orientation.signs 8 0x823082a686a53254438280728542823053979354325453424385539785a6865493823270821085a682a68165806598648654708385a680658754))).map Grid.toRows)
private def box36647_15_gram441_run24 : Option (Grid 11) := box36647_15_gram441_run24Rows.map Grid.ofRows
private theorem box36647_15_gram441_run24_eq : (box36647_15_gram441_run16.bind (run row36647Orientation.signs 8 0x823082a686a53254438280728542823053979354325453424385539785a6865493823270821085a682a68165806598648654708385a680658754)) = box36647_15_gram441_run24 := by decide +kernel

private def box36647_15_gram441_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram441_run24.bind (run row36647Orientation.signs 8 0x823082a686a53254438280728542823053979354325453424385539785a6865493823270821085a682a6))).map Grid.toRows)
private def box36647_15_gram441_run32 : Option (Grid 11) := box36647_15_gram441_run32Rows.map Grid.ofRows
private theorem box36647_15_gram441_run32_eq : (box36647_15_gram441_run24.bind (run row36647Orientation.signs 8 0x823082a686a53254438280728542823053979354325453424385539785a6865493823270821085a682a6)) = box36647_15_gram441_run32 := by decide +kernel

private def box36647_15_gram441_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram441_run32.bind (run row36647Orientation.signs 8 0x823082a686a53254438280728542823053979354325453424385))).map Grid.toRows)
private def box36647_15_gram441_run40 : Option (Grid 11) := box36647_15_gram441_run40Rows.map Grid.ofRows
private theorem box36647_15_gram441_run40_eq : (box36647_15_gram441_run32.bind (run row36647Orientation.signs 8 0x823082a686a53254438280728542823053979354325453424385)) = box36647_15_gram441_run40 := by decide +kernel

private def box36647_15_gram441_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram441_run40.bind (run row36647Orientation.signs 5 0x823082a686a532544382))).map Grid.toRows)
private def box36647_15_gram441_run48 : Option (Grid 11) := box36647_15_gram441_run48Rows.map Grid.ofRows
private theorem box36647_15_gram441_run48_eq : (box36647_15_gram441_run40.bind (run row36647Orientation.signs 5 0x823082a686a532544382)) = box36647_15_gram441_run48 := by decide +kernel

private theorem box36647_15_gram441_run : box36647_15_gram440_left.bind (run row36647Orientation.signs 53 0x823082a686a53254438280728542823053979354325453424385539785a6865493823270821085a682a68165806598648654708385a68065875486546052506185a692a68194a96486549254725491546052502185a67495a465a2654265216595648564865461546152) = box36647_15_gram441_run48 :=
  run_from_eq row36647Orientation.signs 8 45 0x823082a686a53254438280728542823053979354325453424385539785a6865493823270821085a682a68165806598648654708385a68065875486546052506185a692a68194a96486549254725491546052502185a67495a465a2654265216595648564865461546152 box36647_15_gram441_run0_eq (run_from_eq row36647Orientation.signs 8 37 0x823082a686a53254438280728542823053979354325453424385539785a6865493823270821085a682a68165806598648654708385a68065875486546052506185a692a68194a96486549254725491546052502185a67495a465 box36647_15_gram441_run8_eq (run_from_eq row36647Orientation.signs 8 29 0x823082a686a53254438280728542823053979354325453424385539785a6865493823270821085a682a68165806598648654708385a68065875486546052506185a692a68194a9648654 box36647_15_gram441_run16_eq (run_from_eq row36647Orientation.signs 8 21 0x823082a686a53254438280728542823053979354325453424385539785a6865493823270821085a682a68165806598648654708385a680658754 box36647_15_gram441_run24_eq (run_from_eq row36647Orientation.signs 8 13 0x823082a686a53254438280728542823053979354325453424385539785a6865493823270821085a682a6 box36647_15_gram441_run32_eq (run_from_eq row36647Orientation.signs 8 5 0x823082a686a53254438280728542823053979354325453424385 box36647_15_gram441_run40_eq (box36647_15_gram441_run48_eq))))))

def box36647_15_gram441 : Tree 11 := .close 53 0x823082a686a53254438280728542823053979354325453424385539785a6865493823270821085a682a68165806598648654708385a68065875486546052506185a692a68194a96486549254725491546052502185a67495a465a2654265216595648564865461546152
private theorem box36647_15_gram441_checked : box36647_15_gram441.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram440_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram441_run (by decide +kernel)

private def box36647_15_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram440_right.bind (run row36647Orientation.signs 8 0x85a68065875486546052506185a686546052502185a67495a2652165956461546152))).map Grid.toRows)
private def box36647_15_gram442_run0 : Option (Grid 11) := box36647_15_gram442_run0Rows.map Grid.ofRows
private theorem box36647_15_gram442_run0_eq : (box36647_15_gram440_right.bind (run row36647Orientation.signs 8 0x85a68065875486546052506185a686546052502185a67495a2652165956461546152)) = box36647_15_gram442_run0 := by decide +kernel

private def box36647_15_gram442_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram442_run0.bind (run row36647Orientation.signs 8 0x85a68065875486546052506185a686546052))).map Grid.toRows)
private def box36647_15_gram442_run8 : Option (Grid 11) := box36647_15_gram442_run8Rows.map Grid.ofRows
private theorem box36647_15_gram442_run8_eq : (box36647_15_gram442_run0.bind (run row36647Orientation.signs 8 0x85a68065875486546052506185a686546052)) = box36647_15_gram442_run8 := by decide +kernel

private def box36647_15_gram442_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram442_run8.bind (run row36647Orientation.signs 1 0x85a6))).map Grid.toRows)
private def box36647_15_gram442_run16 : Option (Grid 11) := box36647_15_gram442_run16Rows.map Grid.ofRows
private theorem box36647_15_gram442_run16_eq : (box36647_15_gram442_run8.bind (run row36647Orientation.signs 1 0x85a6)) = box36647_15_gram442_run16 := by decide +kernel

private theorem box36647_15_gram442_run : box36647_15_gram440_right.bind (run row36647Orientation.signs 17 0x85a68065875486546052506185a686546052502185a67495a2652165956461546152) = box36647_15_gram442_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x85a68065875486546052506185a686546052502185a67495a2652165956461546152 box36647_15_gram442_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x85a68065875486546052506185a686546052 box36647_15_gram442_run8_eq (box36647_15_gram442_run16_eq))

private def box36647_15_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram442_run16 0 0 4 5 (23055288560168) false).map Grid.toRows)
private def box36647_15_gram442_left : Option (Grid 11) := box36647_15_gram442_leftRows.map Grid.ofRows
private theorem box36647_15_gram442_left_eq : splitChild? row36647Orientation.signs box36647_15_gram442_run16 0 0 4 5 (23055288560168) false = box36647_15_gram442_left := by decide +kernel

private def box36647_15_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram442_run16 0 0 4 5 (23055288560168) true).map Grid.toRows)
private def box36647_15_gram442_right : Option (Grid 11) := box36647_15_gram442_rightRows.map Grid.ofRows
private theorem box36647_15_gram442_right_eq : splitChild? row36647Orientation.signs box36647_15_gram442_run16 0 0 4 5 (23055288560168) true = box36647_15_gram442_right := by decide +kernel

private def box36647_15_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram442_left.bind (run row36647Orientation.signs 8 0xa5828542823085a682a632748654725443823270821085a682a681a674954265a1658065819495648564865491547083))).map Grid.toRows)
private def box36647_15_gram443_run0 : Option (Grid 11) := box36647_15_gram443_run0Rows.map Grid.ofRows
private theorem box36647_15_gram443_run0_eq : (box36647_15_gram442_left.bind (run row36647Orientation.signs 8 0xa5828542823085a682a632748654725443823270821085a682a681a674954265a1658065819495648564865491547083)) = box36647_15_gram443_run0 := by decide +kernel

private def box36647_15_gram443_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram443_run0.bind (run row36647Orientation.signs 8 0xa5828542823085a682a632748654725443823270821085a682a681a674954265))).map Grid.toRows)
private def box36647_15_gram443_run8 : Option (Grid 11) := box36647_15_gram443_run8Rows.map Grid.ofRows
private theorem box36647_15_gram443_run8_eq : (box36647_15_gram443_run0.bind (run row36647Orientation.signs 8 0xa5828542823085a682a632748654725443823270821085a682a681a674954265)) = box36647_15_gram443_run8 := by decide +kernel

private def box36647_15_gram443_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram443_run8.bind (run row36647Orientation.signs 8 0xa5828542823085a682a6327486547254))).map Grid.toRows)
private def box36647_15_gram443_run16 : Option (Grid 11) := box36647_15_gram443_run16Rows.map Grid.ofRows
private theorem box36647_15_gram443_run16_eq : (box36647_15_gram443_run8.bind (run row36647Orientation.signs 8 0xa5828542823085a682a6327486547254)) = box36647_15_gram443_run16 := by decide +kernel

private theorem box36647_15_gram443_run : box36647_15_gram442_left.bind (run row36647Orientation.signs 24 0xa5828542823085a682a632748654725443823270821085a682a681a674954265a1658065819495648564865491547083) = box36647_15_gram443_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0xa5828542823085a682a632748654725443823270821085a682a681a674954265a1658065819495648564865491547083 box36647_15_gram443_run0_eq (run_from_eq row36647Orientation.signs 8 8 0xa5828542823085a682a632748654725443823270821085a682a681a674954265 box36647_15_gram443_run8_eq (box36647_15_gram443_run16_eq))

def box36647_15_gram443 : Tree 11 := .close 24 0xa5828542823085a682a632748654725443823270821085a682a681a674954265a1658065819495648564865491547083
private theorem box36647_15_gram443_checked : box36647_15_gram443.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram442_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram443_run (by decide +kernel)

private def box36647_15_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram442_right.bind (run row36647Orientation.signs 8 0xa054a482823032744382821082a681a68194865472549154805440515021327085a674954265216595648654615470834251))).map Grid.toRows)
private def box36647_15_gram444_run0 : Option (Grid 11) := box36647_15_gram444_run0Rows.map Grid.ofRows
private theorem box36647_15_gram444_run0_eq : (box36647_15_gram442_right.bind (run row36647Orientation.signs 8 0xa054a482823032744382821082a681a68194865472549154805440515021327085a674954265216595648654615470834251)) = box36647_15_gram444_run0 := by decide +kernel

private def box36647_15_gram444_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram444_run0.bind (run row36647Orientation.signs 8 0xa054a482823032744382821082a681a68194865472549154805440515021327085a6))).map Grid.toRows)
private def box36647_15_gram444_run8 : Option (Grid 11) := box36647_15_gram444_run8Rows.map Grid.ofRows
private theorem box36647_15_gram444_run8_eq : (box36647_15_gram444_run0.bind (run row36647Orientation.signs 8 0xa054a482823032744382821082a681a68194865472549154805440515021327085a6)) = box36647_15_gram444_run8 := by decide +kernel

private def box36647_15_gram444_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram444_run8.bind (run row36647Orientation.signs 8 0xa054a482823032744382821082a681a68194))).map Grid.toRows)
private def box36647_15_gram444_run16 : Option (Grid 11) := box36647_15_gram444_run16Rows.map Grid.ofRows
private theorem box36647_15_gram444_run16_eq : (box36647_15_gram444_run8.bind (run row36647Orientation.signs 8 0xa054a482823032744382821082a681a68194)) = box36647_15_gram444_run16 := by decide +kernel

private def box36647_15_gram444_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram444_run16.bind (run row36647Orientation.signs 1 0xa054))).map Grid.toRows)
private def box36647_15_gram444_run24 : Option (Grid 11) := box36647_15_gram444_run24Rows.map Grid.ofRows
private theorem box36647_15_gram444_run24_eq : (box36647_15_gram444_run16.bind (run row36647Orientation.signs 1 0xa054)) = box36647_15_gram444_run24 := by decide +kernel

private theorem box36647_15_gram444_run : box36647_15_gram442_right.bind (run row36647Orientation.signs 25 0xa054a482823032744382821082a681a68194865472549154805440515021327085a674954265216595648654615470834251) = box36647_15_gram444_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0xa054a482823032744382821082a681a68194865472549154805440515021327085a674954265216595648654615470834251 box36647_15_gram444_run0_eq (run_from_eq row36647Orientation.signs 8 9 0xa054a482823032744382821082a681a68194865472549154805440515021327085a6 box36647_15_gram444_run8_eq (run_from_eq row36647Orientation.signs 8 1 0xa054a482823032744382821082a681a68194 box36647_15_gram444_run16_eq (box36647_15_gram444_run24_eq)))

def box36647_15_gram444 : Tree 11 := .close 25 0xa054a482823032744382821082a681a68194865472549154805440515021327085a674954265216595648654615470834251
private theorem box36647_15_gram444_checked : box36647_15_gram444.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram442_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram444_run (by decide +kernel)

def box36647_15_gram442 : Tree 11 := .split 17 0x85a68065875486546052506185a686546052502185a67495a2652165956461546152 4 5 (23055288560168) box36647_15_gram443 box36647_15_gram444
private theorem box36647_15_gram442_checked : box36647_15_gram442.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram440_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram442_run box36647_15_gram442_left_eq box36647_15_gram442_right_eq box36647_15_gram443_checked box36647_15_gram444_checked

def box36647_15_gram440 : Tree 11 := .split 11 0x85a6865485a6865485a6865485a62165615486a46194 5 6 (115145091884018) box36647_15_gram441 box36647_15_gram442
private theorem box36647_15_gram440_checked : box36647_15_gram440.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram434_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram440_run box36647_15_gram440_left_eq box36647_15_gram440_right_eq box36647_15_gram441_checked box36647_15_gram442_checked

def box36647_15_gram434 : Tree 11 := .split 2 0x91549564 4 6 (-188816934543098) box36647_15_gram435 box36647_15_gram440
private theorem box36647_15_gram434_checked : box36647_15_gram434.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram426_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram434_run box36647_15_gram434_left_eq box36647_15_gram434_right_eq box36647_15_gram435_checked box36647_15_gram440_checked

def box36647_15_gram426 : Tree 11 := .split 8 0x43a821a6a46561949154a45242a6a265 4 5 (16915968338578) box36647_15_gram427 box36647_15_gram434
theorem box36647_15_gram426_checked : box36647_15_gram426.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram425_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram426_run box36647_15_gram426_left_eq box36647_15_gram426_right_eq box36647_15_gram427_checked box36647_15_gram434_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
