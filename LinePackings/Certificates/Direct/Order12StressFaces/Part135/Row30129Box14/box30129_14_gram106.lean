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
private theorem box30129_14_gram106_run : box30129_14_gram86_right.bind (run row30129Orientation.signs 0 0x0) = box30129_14_gram86_right :=
  run_from_zero row30129Orientation.signs 0 box30129_14_gram86_right

private def box30129_14_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram86_right 0 0 4 5 (74983650737726) false).map Grid.toRows)
private def box30129_14_gram106_left : Option (Grid 12) := box30129_14_gram106_leftRows.map Grid.ofRows
private theorem box30129_14_gram106_left_eq : splitChild? row30129Orientation.signs box30129_14_gram86_right 0 0 4 5 (74983650737726) false = box30129_14_gram106_left := by decide +kernel

private def box30129_14_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram86_right 0 0 4 5 (74983650737726) true).map Grid.toRows)
private def box30129_14_gram106_right : Option (Grid 12) := box30129_14_gram106_rightRows.map Grid.ofRows
private theorem box30129_14_gram106_right_eq : splitChild? row30129Orientation.signs box30129_14_gram86_right 0 0 4 5 (74983650737726) true = box30129_14_gram106_right := by decide +kernel

private def box30129_14_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram106_left.bind (run row30129Orientation.signs 18 0xb784b754875474b9b4877594b784b7548754549174b9b4857594b75491545491b4959154))).map Grid.toRows)
private def box30129_14_gram107_run0 : Option (Grid 12) := box30129_14_gram107_run0Rows.map Grid.ofRows
private theorem box30129_14_gram107_run0_eq : (box30129_14_gram106_left.bind (run row30129Orientation.signs 18 0xb784b754875474b9b4877594b784b7548754549174b9b4857594b75491545491b4959154)) = box30129_14_gram107_run0 := by decide +kernel

private theorem box30129_14_gram107_run : box30129_14_gram106_left.bind (run row30129Orientation.signs 18 0xb784b754875474b9b4877594b784b7548754549174b9b4857594b75491545491b4959154) = box30129_14_gram107_run0 :=
  box30129_14_gram107_run0_eq

def box30129_14_gram107 : Tree 12 := .close 18 0xb784b754875474b9b4877594b784b7548754549174b9b4857594b75491545491b4959154
private theorem box30129_14_gram107_checked : box30129_14_gram107.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram106_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram107_run (by decide +kernel)

private def box30129_14_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram106_right.bind (run row30129Orientation.signs 3 0xb48575a49154))).map Grid.toRows)
private def box30129_14_gram108_run0 : Option (Grid 12) := box30129_14_gram108_run0Rows.map Grid.ofRows
private theorem box30129_14_gram108_run0_eq : (box30129_14_gram106_right.bind (run row30129Orientation.signs 3 0xb48575a49154)) = box30129_14_gram108_run0 := by decide +kernel

private theorem box30129_14_gram108_run : box30129_14_gram106_right.bind (run row30129Orientation.signs 3 0xb48575a49154) = box30129_14_gram108_run0 :=
  box30129_14_gram108_run0_eq

private def box30129_14_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram108_run0 0 0 2 8 (-107175707698617) false).map Grid.toRows)
private def box30129_14_gram108_left : Option (Grid 12) := box30129_14_gram108_leftRows.map Grid.ofRows
private theorem box30129_14_gram108_left_eq : splitChild? row30129Orientation.signs box30129_14_gram108_run0 0 0 2 8 (-107175707698617) false = box30129_14_gram108_left := by decide +kernel

private def box30129_14_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram108_run0 0 0 2 8 (-107175707698617) true).map Grid.toRows)
private def box30129_14_gram108_right : Option (Grid 12) := box30129_14_gram108_rightRows.map Grid.ofRows
private theorem box30129_14_gram108_right_eq : splitChild? row30129Orientation.signs box30129_14_gram108_run0 0 0 2 8 (-107175707698617) true = box30129_14_gram108_right := by decide +kernel

private def box30129_14_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram108_left.bind (run row30129Orientation.signs 1 0x8652))).map Grid.toRows)
private def box30129_14_gram109_run0 : Option (Grid 12) := box30129_14_gram109_run0Rows.map Grid.ofRows
private theorem box30129_14_gram109_run0_eq : (box30129_14_gram108_left.bind (run row30129Orientation.signs 1 0x8652)) = box30129_14_gram109_run0 := by decide +kernel

private theorem box30129_14_gram109_run : box30129_14_gram108_left.bind (run row30129Orientation.signs 1 0x8652) = box30129_14_gram109_run0 :=
  box30129_14_gram109_run0_eq

private def box30129_14_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram109_run0 0 0 5 8 (-57961003630782) false).map Grid.toRows)
private def box30129_14_gram109_left : Option (Grid 12) := box30129_14_gram109_leftRows.map Grid.ofRows
private theorem box30129_14_gram109_left_eq : splitChild? row30129Orientation.signs box30129_14_gram109_run0 0 0 5 8 (-57961003630782) false = box30129_14_gram109_left := by decide +kernel

private def box30129_14_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram109_run0 0 0 5 8 (-57961003630782) true).map Grid.toRows)
private def box30129_14_gram109_right : Option (Grid 12) := box30129_14_gram109_rightRows.map Grid.ofRows
private theorem box30129_14_gram109_right_eq : splitChild? row30129Orientation.signs box30129_14_gram109_run0 0 0 5 8 (-57961003630782) true = box30129_14_gram109_right := by decide +kernel

private def box30129_14_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram109_left.bind (run row30129Orientation.signs 12 0x219442b8b265658286b5658286b5ba85b485b285a2856582))).map Grid.toRows)
private def box30129_14_gram110_run0 : Option (Grid 12) := box30129_14_gram110_run0Rows.map Grid.ofRows
private theorem box30129_14_gram110_run0_eq : (box30129_14_gram109_left.bind (run row30129Orientation.signs 12 0x219442b8b265658286b5658286b5ba85b485b285a2856582)) = box30129_14_gram110_run0 := by decide +kernel

private theorem box30129_14_gram110_run : box30129_14_gram109_left.bind (run row30129Orientation.signs 12 0x219442b8b265658286b5658286b5ba85b485b285a2856582) = box30129_14_gram110_run0 :=
  box30129_14_gram110_run0_eq

private def box30129_14_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram110_run0 0 0 4 5 (96116716691252) false).map Grid.toRows)
private def box30129_14_gram110_left : Option (Grid 12) := box30129_14_gram110_leftRows.map Grid.ofRows
private theorem box30129_14_gram110_left_eq : splitChild? row30129Orientation.signs box30129_14_gram110_run0 0 0 4 5 (96116716691252) false = box30129_14_gram110_left := by decide +kernel

private def box30129_14_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram110_run0 0 0 4 5 (96116716691252) true).map Grid.toRows)
private def box30129_14_gram110_right : Option (Grid 12) := box30129_14_gram110_rightRows.map Grid.ofRows
private theorem box30129_14_gram110_right_eq : splitChild? row30129Orientation.signs box30129_14_gram110_run0 0 0 4 5 (96116716691252) true = box30129_14_gram110_right := by decide +kernel

private def box30129_14_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram110_left.bind (run row30129Orientation.signs 19 0x86b56582321086b5658250213120321086b5725421546582312086b572a54285759421544251))).map Grid.toRows)
private def box30129_14_gram111_run0 : Option (Grid 12) := box30129_14_gram111_run0Rows.map Grid.ofRows
private theorem box30129_14_gram111_run0_eq : (box30129_14_gram110_left.bind (run row30129Orientation.signs 19 0x86b56582321086b5658250213120321086b5725421546582312086b572a54285759421544251)) = box30129_14_gram111_run0 := by decide +kernel

private theorem box30129_14_gram111_run : box30129_14_gram110_left.bind (run row30129Orientation.signs 19 0x86b56582321086b5658250213120321086b5725421546582312086b572a54285759421544251) = box30129_14_gram111_run0 :=
  box30129_14_gram111_run0_eq

private def box30129_14_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram111_run0 0 0 2 8 (-124201326705932) false).map Grid.toRows)
private def box30129_14_gram111_left : Option (Grid 12) := box30129_14_gram111_leftRows.map Grid.ofRows
private theorem box30129_14_gram111_left_eq : splitChild? row30129Orientation.signs box30129_14_gram111_run0 0 0 2 8 (-124201326705932) false = box30129_14_gram111_left := by decide +kernel

private def box30129_14_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram111_run0 0 0 2 8 (-124201326705932) true).map Grid.toRows)
private def box30129_14_gram111_right : Option (Grid 12) := box30129_14_gram111_rightRows.map Grid.ofRows
private theorem box30129_14_gram111_right_eq : splitChild? row30129Orientation.signs box30129_14_gram111_run0 0 0 2 8 (-124201326705932) true = box30129_14_gram111_right := by decide +kernel

private def box30129_14_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram111_left.bind (run row30129Orientation.signs 32 0x7041402121707120721042b871957085b465876486547654725470637642645140515041758064507230612064856085b26587647654706365828062406286528052605250425041645086b5648560857654658250828062406286526052504186b5648565824062865286b56485608565825082806286526052408164b886b5b2856582865281528052))).map Grid.toRows)
private def box30129_14_gram112_run0 : Option (Grid 12) := box30129_14_gram112_run0Rows.map Grid.ofRows
private theorem box30129_14_gram112_run0_eq : (box30129_14_gram111_left.bind (run row30129Orientation.signs 32 0x7041402121707120721042b871957085b465876486547654725470637642645140515041758064507230612064856085b26587647654706365828062406286528052605250425041645086b5648560857654658250828062406286526052504186b5648565824062865286b56485608565825082806286526052408164b886b5b2856582865281528052)) = box30129_14_gram112_run0 := by decide +kernel

private def box30129_14_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram112_run0.bind (run row30129Orientation.signs 32 0x7041402121707120721042b871957085b465876486547654725470637642645140515041758064507230612064856085b265876476547063658280624062865280526052504250416450))).map Grid.toRows)
private def box30129_14_gram112_run32 : Option (Grid 12) := box30129_14_gram112_run32Rows.map Grid.ofRows
private theorem box30129_14_gram112_run32_eq : (box30129_14_gram112_run0.bind (run row30129Orientation.signs 32 0x7041402121707120721042b871957085b465876486547654725470637642645140515041758064507230612064856085b265876476547063658280624062865280526052504250416450)) = box30129_14_gram112_run32 := by decide +kernel

private def box30129_14_gram112_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram112_run32.bind (run row30129Orientation.signs 5 0x70414021217071207210))).map Grid.toRows)
private def box30129_14_gram112_run64 : Option (Grid 12) := box30129_14_gram112_run64Rows.map Grid.ofRows
private theorem box30129_14_gram112_run64_eq : (box30129_14_gram112_run32.bind (run row30129Orientation.signs 5 0x70414021217071207210)) = box30129_14_gram112_run64 := by decide +kernel

private theorem box30129_14_gram112_run : box30129_14_gram111_left.bind (run row30129Orientation.signs 69 0x7041402121707120721042b871957085b465876486547654725470637642645140515041758064507230612064856085b26587647654706365828062406286528052605250425041645086b5648560857654658250828062406286526052504186b5648565824062865286b56485608565825082806286526052408164b886b5b2856582865281528052) = box30129_14_gram112_run64 :=
  run_from_eq row30129Orientation.signs 32 37 0x7041402121707120721042b871957085b465876486547654725470637642645140515041758064507230612064856085b26587647654706365828062406286528052605250425041645086b5648560857654658250828062406286526052504186b5648565824062865286b56485608565825082806286526052408164b886b5b2856582865281528052 box30129_14_gram112_run0_eq (run_from_eq row30129Orientation.signs 32 5 0x7041402121707120721042b871957085b465876486547654725470637642645140515041758064507230612064856085b265876476547063658280624062865280526052504250416450 box30129_14_gram112_run32_eq (box30129_14_gram112_run64_eq))

def box30129_14_gram112 : Tree 12 := .close 69 0x7041402121707120721042b871957085b465876486547654725470637642645140515041758064507230612064856085b26587647654706365828062406286528052605250425041645086b5648560857654658250828062406286526052504186b5648565824062865286b56485608565825082806286526052408164b886b5b2856582865281528052
private theorem box30129_14_gram112_checked : box30129_14_gram112.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram111_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram112_run (by decide +kernel)

private def box30129_14_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram111_right.bind (run row30129Orientation.signs 4 0x8254548285424285))).map Grid.toRows)
private def box30129_14_gram113_run0 : Option (Grid 12) := box30129_14_gram113_run0Rows.map Grid.ofRows
private theorem box30129_14_gram113_run0_eq : (box30129_14_gram111_right.bind (run row30129Orientation.signs 4 0x8254548285424285)) = box30129_14_gram113_run0 := by decide +kernel

private theorem box30129_14_gram113_run : box30129_14_gram111_right.bind (run row30129Orientation.signs 4 0x8254548285424285) = box30129_14_gram113_run0 :=
  box30129_14_gram113_run0_eq

def box30129_14_gram113 : Tree 12 := .close 4 0x8254548285424285
private theorem box30129_14_gram113_checked : box30129_14_gram113.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram111_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram113_run (by decide +kernel)

def box30129_14_gram111 : Tree 12 := .split 19 0x86b56582321086b5658250213120321086b5725421546582312086b572a54285759421544251 2 8 (-124201326705932) box30129_14_gram112 box30129_14_gram113
private theorem box30129_14_gram111_checked : box30129_14_gram111.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram110_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram111_run box30129_14_gram111_left_eq box30129_14_gram111_right_eq box30129_14_gram112_checked box30129_14_gram113_checked

private def box30129_14_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram110_right.bind (run row30129Orientation.signs 25 0x6032321042b886b5b265219465823120321042b886b5b26565823120321086b521943120321042b8b485b194915421544251))).map Grid.toRows)
private def box30129_14_gram114_run0 : Option (Grid 12) := box30129_14_gram114_run0Rows.map Grid.ofRows
private theorem box30129_14_gram114_run0_eq : (box30129_14_gram110_right.bind (run row30129Orientation.signs 25 0x6032321042b886b5b265219465823120321042b886b5b26565823120321086b521943120321042b8b485b194915421544251)) = box30129_14_gram114_run0 := by decide +kernel

private theorem box30129_14_gram114_run : box30129_14_gram110_right.bind (run row30129Orientation.signs 25 0x6032321042b886b5b265219465823120321042b886b5b26565823120321086b521943120321042b8b485b194915421544251) = box30129_14_gram114_run0 :=
  box30129_14_gram114_run0_eq

private def box30129_14_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram114_run0 0 0 2 8 (-124201326705932) false).map Grid.toRows)
private def box30129_14_gram114_left : Option (Grid 12) := box30129_14_gram114_leftRows.map Grid.ofRows
private theorem box30129_14_gram114_left_eq : splitChild? row30129Orientation.signs box30129_14_gram114_run0 0 0 2 8 (-124201326705932) false = box30129_14_gram114_left := by decide +kernel

private def box30129_14_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram114_run0 0 0 2 8 (-124201326705932) true).map Grid.toRows)
private def box30129_14_gram114_right : Option (Grid 12) := box30129_14_gram114_rightRows.map Grid.ofRows
private theorem box30129_14_gram114_right_eq : splitChild? row30129Orientation.signs box30129_14_gram114_run0 0 0 2 8 (-124201326705932) true = box30129_14_gram114_right := by decide +kernel

private def box30129_14_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram114_left.bind (run row30129Orientation.signs 32 0x7630608576547054706365824062865280524052864276426042504264515041612064b842b86085b2657264765472546154658240628652805260528642504264514051504161ba64b842b886b5a685b26572a4b294a68265824062a6528652a45261526142504264b842b886b572a56485b285a285b185b2652194658286528152))).map Grid.toRows)
private def box30129_14_gram115_run0 : Option (Grid 12) := box30129_14_gram115_run0Rows.map Grid.ofRows
private theorem box30129_14_gram115_run0_eq : (box30129_14_gram114_left.bind (run row30129Orientation.signs 32 0x7630608576547054706365824062865280524052864276426042504264515041612064b842b86085b2657264765472546154658240628652805260528642504264514051504161ba64b842b886b5a685b26572a4b294a68265824062a6528652a45261526142504264b842b886b572a56485b285a285b185b2652194658286528152)) = box30129_14_gram115_run0 := by decide +kernel

private def box30129_14_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram115_run0.bind (run row30129Orientation.signs 32 0x7630608576547054706365824062865280524052864276426042504264515041612064b842b86085b265726476547254615465824062865280526052864250426451))).map Grid.toRows)
private def box30129_14_gram115_run32 : Option (Grid 12) := box30129_14_gram115_run32Rows.map Grid.ofRows
private theorem box30129_14_gram115_run32_eq : (box30129_14_gram115_run0.bind (run row30129Orientation.signs 32 0x7630608576547054706365824062865280524052864276426042504264515041612064b842b86085b265726476547254615465824062865280526052864250426451)) = box30129_14_gram115_run32 := by decide +kernel

private def box30129_14_gram115_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram115_run32.bind (run row30129Orientation.signs 1 0x7630))).map Grid.toRows)
private def box30129_14_gram115_run64 : Option (Grid 12) := box30129_14_gram115_run64Rows.map Grid.ofRows
private theorem box30129_14_gram115_run64_eq : (box30129_14_gram115_run32.bind (run row30129Orientation.signs 1 0x7630)) = box30129_14_gram115_run64 := by decide +kernel

private theorem box30129_14_gram115_run : box30129_14_gram114_left.bind (run row30129Orientation.signs 65 0x7630608576547054706365824062865280524052864276426042504264515041612064b842b86085b2657264765472546154658240628652805260528642504264514051504161ba64b842b886b5a685b26572a4b294a68265824062a6528652a45261526142504264b842b886b572a56485b285a285b185b2652194658286528152) = box30129_14_gram115_run64 :=
  run_from_eq row30129Orientation.signs 32 33 0x7630608576547054706365824062865280524052864276426042504264515041612064b842b86085b2657264765472546154658240628652805260528642504264514051504161ba64b842b886b5a685b26572a4b294a68265824062a6528652a45261526142504264b842b886b572a56485b285a285b185b2652194658286528152 box30129_14_gram115_run0_eq (run_from_eq row30129Orientation.signs 32 1 0x7630608576547054706365824062865280524052864276426042504264515041612064b842b86085b265726476547254615465824062865280526052864250426451 box30129_14_gram115_run32_eq (box30129_14_gram115_run64_eq))

def box30129_14_gram115 : Tree 12 := .close 65 0x7630608576547054706365824062865280524052864276426042504264515041612064b842b86085b2657264765472546154658240628652805260528642504264514051504161ba64b842b886b5a685b26572a4b294a68265824062a6528652a45261526142504264b842b886b572a56485b285a285b185b2652194658286528152
private theorem box30129_14_gram115_checked : box30129_14_gram115.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram114_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram115_run (by decide +kernel)

private def box30129_14_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram114_right.bind (run row30129Orientation.signs 24 0x651061b560b550b26582b562b0626152b0526052502186b5b265b594b1942194b2846582b48242b886b5b265b2946582))).map Grid.toRows)
private def box30129_14_gram116_run0 : Option (Grid 12) := box30129_14_gram116_run0Rows.map Grid.ofRows
private theorem box30129_14_gram116_run0_eq : (box30129_14_gram114_right.bind (run row30129Orientation.signs 24 0x651061b560b550b26582b562b0626152b0526052502186b5b265b594b1942194b2846582b48242b886b5b265b2946582)) = box30129_14_gram116_run0 := by decide +kernel

private theorem box30129_14_gram116_run : box30129_14_gram114_right.bind (run row30129Orientation.signs 24 0x651061b560b550b26582b562b0626152b0526052502186b5b265b594b1942194b2846582b48242b886b5b265b2946582) = box30129_14_gram116_run0 :=
  box30129_14_gram116_run0_eq

def box30129_14_gram116 : Tree 12 := .close 24 0x651061b560b550b26582b562b0626152b0526052502186b5b265b594b1942194b2846582b48242b886b5b265b2946582
private theorem box30129_14_gram116_checked : box30129_14_gram116.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram114_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram116_run (by decide +kernel)

def box30129_14_gram114 : Tree 12 := .split 25 0x6032321042b886b5b265219465823120321042b886b5b26565823120321086b521943120321042b8b485b194915421544251 2 8 (-124201326705932) box30129_14_gram115 box30129_14_gram116
private theorem box30129_14_gram114_checked : box30129_14_gram114.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram110_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram114_run box30129_14_gram114_left_eq box30129_14_gram114_right_eq box30129_14_gram115_checked box30129_14_gram116_checked

def box30129_14_gram110 : Tree 12 := .split 12 0x219442b8b265658286b5658286b5ba85b485b285a2856582 4 5 (96116716691252) box30129_14_gram111 box30129_14_gram114
private theorem box30129_14_gram110_checked : box30129_14_gram110.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram109_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram110_run box30129_14_gram110_left_eq box30129_14_gram110_right_eq box30129_14_gram111_checked box30129_14_gram114_checked

private def box30129_14_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram109_right.bind (run row30129Orientation.signs 29 0x42b8b48786b5b2652194b184b7546582865242b8b48786b5b2656582865286b581a4b7546582a652865264b886b5ba85b485b285a28565828652))).map Grid.toRows)
private def box30129_14_gram117_run0 : Option (Grid 12) := box30129_14_gram117_run0Rows.map Grid.ofRows
private theorem box30129_14_gram117_run0_eq : (box30129_14_gram109_right.bind (run row30129Orientation.signs 29 0x42b8b48786b5b2652194b184b7546582865242b8b48786b5b2656582865286b581a4b7546582a652865264b886b5ba85b485b285a28565828652)) = box30129_14_gram117_run0 := by decide +kernel

private theorem box30129_14_gram117_run : box30129_14_gram109_right.bind (run row30129Orientation.signs 29 0x42b8b48786b5b2652194b184b7546582865242b8b48786b5b2656582865286b581a4b7546582a652865264b886b5ba85b485b285a28565828652) = box30129_14_gram117_run0 :=
  box30129_14_gram117_run0_eq

private def box30129_14_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram117_run0 0 0 4 5 (96116716691252) false).map Grid.toRows)
private def box30129_14_gram117_left : Option (Grid 12) := box30129_14_gram117_leftRows.map Grid.ofRows
private theorem box30129_14_gram117_left_eq : splitChild? row30129Orientation.signs box30129_14_gram117_run0 0 0 4 5 (96116716691252) false = box30129_14_gram117_left := by decide +kernel

private def box30129_14_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram117_run0 0 0 4 5 (96116716691252) true).map Grid.toRows)
private def box30129_14_gram117_right : Option (Grid 12) := box30129_14_gram117_rightRows.map Grid.ofRows
private theorem box30129_14_gram117_right_eq : splitChild? row30129Orientation.signs box30129_14_gram117_run0 0 0 4 5 (96116716691252) true = box30129_14_gram117_right := by decide +kernel

private def box30129_14_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram117_left.bind (run row30129Orientation.signs 32 0x8642645161ba64b842b8b48786b5b265b194b7548754b2548254b154a6826582865261526142b48786b5b485648542857594b754875491542154658286524251))).map Grid.toRows)
private def box30129_14_gram118_run0 : Option (Grid 12) := box30129_14_gram118_run0Rows.map Grid.ofRows
private theorem box30129_14_gram118_run0_eq : (box30129_14_gram117_left.bind (run row30129Orientation.signs 32 0x8642645161ba64b842b8b48786b5b265b194b7548754b2548254b154a6826582865261526142b48786b5b485648542857594b754875491542154658286524251)) = box30129_14_gram118_run0 := by decide +kernel

private theorem box30129_14_gram118_run : box30129_14_gram117_left.bind (run row30129Orientation.signs 32 0x8642645161ba64b842b8b48786b5b265b194b7548754b2548254b154a6826582865261526142b48786b5b485648542857594b754875491542154658286524251) = box30129_14_gram118_run0 :=
  box30129_14_gram118_run0_eq

def box30129_14_gram118 : Tree 12 := .close 32 0x8642645161ba64b842b8b48786b5b265b194b7548754b2548254b154a6826582865261526142b48786b5b485648542857594b754875491542154658286524251
private theorem box30129_14_gram118_checked : box30129_14_gram118.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram117_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram118_run (by decide +kernel)

private def box30129_14_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram117_right.bind (run row30129Orientation.signs 19 0x65416120608580528542614250424051502121946485428542b886b5b485b265915465824251))).map Grid.toRows)
private def box30129_14_gram119_run0 : Option (Grid 12) := box30129_14_gram119_run0Rows.map Grid.ofRows
private theorem box30129_14_gram119_run0_eq : (box30129_14_gram117_right.bind (run row30129Orientation.signs 19 0x65416120608580528542614250424051502121946485428542b886b5b485b265915465824251)) = box30129_14_gram119_run0 := by decide +kernel

private theorem box30129_14_gram119_run : box30129_14_gram117_right.bind (run row30129Orientation.signs 19 0x65416120608580528542614250424051502121946485428542b886b5b485b265915465824251) = box30129_14_gram119_run0 :=
  box30129_14_gram119_run0_eq

def box30129_14_gram119 : Tree 12 := .close 19 0x65416120608580528542614250424051502121946485428542b886b5b485b265915465824251
private theorem box30129_14_gram119_checked : box30129_14_gram119.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram117_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram119_run (by decide +kernel)

def box30129_14_gram117 : Tree 12 := .split 29 0x42b8b48786b5b2652194b184b7546582865242b8b48786b5b2656582865286b581a4b7546582a652865264b886b5ba85b485b285a28565828652 4 5 (96116716691252) box30129_14_gram118 box30129_14_gram119
private theorem box30129_14_gram117_checked : box30129_14_gram117.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram109_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram117_run box30129_14_gram117_left_eq box30129_14_gram117_right_eq box30129_14_gram118_checked box30129_14_gram119_checked

def box30129_14_gram109 : Tree 12 := .split 1 0x8652 5 8 (-57961003630782) box30129_14_gram110 box30129_14_gram117
private theorem box30129_14_gram109_checked : box30129_14_gram109.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram108_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram109_run box30129_14_gram109_left_eq box30129_14_gram109_right_eq box30129_14_gram110_checked box30129_14_gram117_checked

private def box30129_14_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram108_right.bind (run row30129Orientation.signs 6 0x21944251219442b8b2656582))).map Grid.toRows)
private def box30129_14_gram120_run0 : Option (Grid 12) := box30129_14_gram120_run0Rows.map Grid.ofRows
private theorem box30129_14_gram120_run0_eq : (box30129_14_gram108_right.bind (run row30129Orientation.signs 6 0x21944251219442b8b2656582)) = box30129_14_gram120_run0 := by decide +kernel

private theorem box30129_14_gram120_run : box30129_14_gram108_right.bind (run row30129Orientation.signs 6 0x21944251219442b8b2656582) = box30129_14_gram120_run0 :=
  box30129_14_gram120_run0_eq

private def box30129_14_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram120_run0 0 0 5 8 (-57961003630782) false).map Grid.toRows)
private def box30129_14_gram120_left : Option (Grid 12) := box30129_14_gram120_leftRows.map Grid.ofRows
private theorem box30129_14_gram120_left_eq : splitChild? row30129Orientation.signs box30129_14_gram120_run0 0 0 5 8 (-57961003630782) false = box30129_14_gram120_left := by decide +kernel

private def box30129_14_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram120_run0 0 0 5 8 (-57961003630782) true).map Grid.toRows)
private def box30129_14_gram120_right : Option (Grid 12) := box30129_14_gram120_rightRows.map Grid.ofRows
private theorem box30129_14_gram120_right_eq : splitChild? row30129Orientation.signs box30129_14_gram120_run0 0 0 5 8 (-57961003630782) true = box30129_14_gram120_right := by decide +kernel

private def box30129_14_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram120_left.bind (run row30129Orientation.signs 32 0x605265b150b1b561612061b5b165b18460b26582b562b0628152b052864250b16451612061ba42b8a6b564b581b560b5ba85b185b2652194b284b18450b26582b482b562b06281526152b052605250b142b881b5b185b2652194b284b18486b26582b562b0628152b05260325021321064b842b8b26581a42194b28486b26582a482a4523120321042b8b26586b26582b5622194b28486b23120321042b82194b284b482425142b8b4982194984242b886b5b2a5b485a2859852))).map Grid.toRows)
private def box30129_14_gram121_run0 : Option (Grid 12) := box30129_14_gram121_run0Rows.map Grid.ofRows
private theorem box30129_14_gram121_run0_eq : (box30129_14_gram120_left.bind (run row30129Orientation.signs 32 0x605265b150b1b561612061b5b165b18460b26582b562b0628152b052864250b16451612061ba42b8a6b564b581b560b5ba85b185b2652194b284b18450b26582b482b562b06281526152b052605250b142b881b5b185b2652194b284b18486b26582b562b0628152b05260325021321064b842b8b26581a42194b28486b26582a482a4523120321042b8b26586b26582b5622194b28486b23120321042b82194b284b482425142b8b4982194984242b886b5b2a5b485a2859852)) = box30129_14_gram121_run0 := by decide +kernel

private def box30129_14_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram121_run0.bind (run row30129Orientation.signs 32 0x605265b150b1b561612061b5b165b18460b26582b562b0628152b052864250b16451612061ba42b8a6b564b581b560b5ba85b185b2652194b284b18450b26582b482b562b06281526152b052605250b142b881b5b185b2652194b284b18486b26582b562b0628152b05260325021321064b842b8b26581a42194))).map Grid.toRows)
private def box30129_14_gram121_run32 : Option (Grid 12) := box30129_14_gram121_run32Rows.map Grid.ofRows
private theorem box30129_14_gram121_run32_eq : (box30129_14_gram121_run0.bind (run row30129Orientation.signs 32 0x605265b150b1b561612061b5b165b18460b26582b562b0628152b052864250b16451612061ba42b8a6b564b581b560b5ba85b185b2652194b284b18450b26582b482b562b06281526152b052605250b142b881b5b185b2652194b284b18486b26582b562b0628152b05260325021321064b842b8b26581a42194)) = box30129_14_gram121_run32 := by decide +kernel

private def box30129_14_gram121_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram121_run32.bind (run row30129Orientation.signs 29 0x605265b150b1b561612061b5b165b18460b26582b562b0628152b052864250b16451612061ba42b8a6b564b581b560b5ba85b185b2652194b284))).map Grid.toRows)
private def box30129_14_gram121_run64 : Option (Grid 12) := box30129_14_gram121_run64Rows.map Grid.ofRows
private theorem box30129_14_gram121_run64_eq : (box30129_14_gram121_run32.bind (run row30129Orientation.signs 29 0x605265b150b1b561612061b5b165b18460b26582b562b0628152b052864250b16451612061ba42b8a6b564b581b560b5ba85b185b2652194b284)) = box30129_14_gram121_run64 := by decide +kernel

private theorem box30129_14_gram121_run : box30129_14_gram120_left.bind (run row30129Orientation.signs 93 0x605265b150b1b561612061b5b165b18460b26582b562b0628152b052864250b16451612061ba42b8a6b564b581b560b5ba85b185b2652194b284b18450b26582b482b562b06281526152b052605250b142b881b5b185b2652194b284b18486b26582b562b0628152b05260325021321064b842b8b26581a42194b28486b26582a482a4523120321042b8b26586b26582b5622194b28486b23120321042b82194b284b482425142b8b4982194984242b886b5b2a5b485a2859852) = box30129_14_gram121_run64 :=
  run_from_eq row30129Orientation.signs 32 61 0x605265b150b1b561612061b5b165b18460b26582b562b0628152b052864250b16451612061ba42b8a6b564b581b560b5ba85b185b2652194b284b18450b26582b482b562b06281526152b052605250b142b881b5b185b2652194b284b18486b26582b562b0628152b05260325021321064b842b8b26581a42194b28486b26582a482a4523120321042b8b26586b26582b5622194b28486b23120321042b82194b284b482425142b8b4982194984242b886b5b2a5b485a2859852 box30129_14_gram121_run0_eq (run_from_eq row30129Orientation.signs 32 29 0x605265b150b1b561612061b5b165b18460b26582b562b0628152b052864250b16451612061ba42b8a6b564b581b560b5ba85b185b2652194b284b18450b26582b482b562b06281526152b052605250b142b881b5b185b2652194b284b18486b26582b562b0628152b05260325021321064b842b8b26581a42194 box30129_14_gram121_run32_eq (box30129_14_gram121_run64_eq))

def box30129_14_gram121 : Tree 12 := .close 93 0x605265b150b1b561612061b5b165b18460b26582b562b0628152b052864250b16451612061ba42b8a6b564b581b560b5ba85b185b2652194b284b18450b26582b482b562b06281526152b052605250b142b881b5b185b2652194b284b18486b26582b562b0628152b05260325021321064b842b8b26581a42194b28486b26582a482a4523120321042b8b26586b26582b5622194b28486b23120321042b82194b284b482425142b8b4982194984242b886b5b2a5b485a2859852
private theorem box30129_14_gram121_checked : box30129_14_gram121.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram120_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram121_run (by decide +kernel)

private def box30129_14_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram120_right.bind (run row30129Orientation.signs 22 0x425154b842b8b49898424251984142b8b487b26581a42194b754658242b886b5b485a485b285658286528152))).map Grid.toRows)
private def box30129_14_gram122_run0 : Option (Grid 12) := box30129_14_gram122_run0Rows.map Grid.ofRows
private theorem box30129_14_gram122_run0_eq : (box30129_14_gram120_right.bind (run row30129Orientation.signs 22 0x425154b842b8b49898424251984142b8b487b26581a42194b754658242b886b5b485a485b285658286528152)) = box30129_14_gram122_run0 := by decide +kernel

private theorem box30129_14_gram122_run : box30129_14_gram120_right.bind (run row30129Orientation.signs 22 0x425154b842b8b49898424251984142b8b487b26581a42194b754658242b886b5b485a485b285658286528152) = box30129_14_gram122_run0 :=
  box30129_14_gram122_run0_eq

def box30129_14_gram122 : Tree 12 := .close 22 0x425154b842b8b49898424251984142b8b487b26581a42194b754658242b886b5b485a485b285658286528152
private theorem box30129_14_gram122_checked : box30129_14_gram122.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram120_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram122_run (by decide +kernel)

def box30129_14_gram120 : Tree 12 := .split 6 0x21944251219442b8b2656582 5 8 (-57961003630782) box30129_14_gram121 box30129_14_gram122
private theorem box30129_14_gram120_checked : box30129_14_gram120.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram108_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram120_run box30129_14_gram120_left_eq box30129_14_gram120_right_eq box30129_14_gram121_checked box30129_14_gram122_checked

def box30129_14_gram108 : Tree 12 := .split 3 0xb48575a49154 2 8 (-107175707698617) box30129_14_gram109 box30129_14_gram120
private theorem box30129_14_gram108_checked : box30129_14_gram108.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram106_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram108_run box30129_14_gram108_left_eq box30129_14_gram108_right_eq box30129_14_gram109_checked box30129_14_gram120_checked

def box30129_14_gram106 : Tree 12 := .split 0 0x0 4 5 (74983650737726) box30129_14_gram107 box30129_14_gram108
theorem box30129_14_gram106_checked : box30129_14_gram106.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram86_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram106_run box30129_14_gram106_left_eq box30129_14_gram106_right_eq box30129_14_gram107_checked box30129_14_gram108_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
