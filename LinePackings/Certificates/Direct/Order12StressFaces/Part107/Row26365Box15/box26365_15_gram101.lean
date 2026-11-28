module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box15.Bounds

/-! # Gram checks for row 26365 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26365_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram77_right.bind (run row26365Orientation.signs 1 0xa165))).map Grid.toRows)
private def box26365_15_gram101_run0 : Option (Grid 12) := box26365_15_gram101_run0Rows.map Grid.ofRows
private theorem box26365_15_gram101_run0_eq : (box26365_15_gram77_right.bind (run row26365Orientation.signs 1 0xa165)) = box26365_15_gram101_run0 := by decide +kernel

private theorem box26365_15_gram101_run : box26365_15_gram77_right.bind (run row26365Orientation.signs 1 0xa165) = box26365_15_gram101_run0 :=
  box26365_15_gram101_run0_eq

private def box26365_15_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram101_run0 0 0 2 4 (-113552515855432) false).map Grid.toRows)
private def box26365_15_gram101_left : Option (Grid 12) := box26365_15_gram101_leftRows.map Grid.ofRows
private theorem box26365_15_gram101_left_eq : splitChild? row26365Orientation.signs box26365_15_gram101_run0 0 0 2 4 (-113552515855432) false = box26365_15_gram101_left := by decide +kernel

private def box26365_15_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram101_run0 0 0 2 4 (-113552515855432) true).map Grid.toRows)
private def box26365_15_gram101_right : Option (Grid 12) := box26365_15_gram101_rightRows.map Grid.ofRows
private theorem box26365_15_gram101_right_eq : splitChild? row26365Orientation.signs box26365_15_gram101_run0 0 0 2 4 (-113552515855432) true = box26365_15_gram101_right := by decide +kernel

private def box26365_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram101_left.bind (run row26365Orientation.signs 9 0x7042a061a1867492a9629642a82132402140))).map Grid.toRows)
private def box26365_15_gram102_run0 : Option (Grid 12) := box26365_15_gram102_run0Rows.map Grid.ofRows
private theorem box26365_15_gram102_run0_eq : (box26365_15_gram101_left.bind (run row26365Orientation.signs 9 0x7042a061a1867492a9629642a82132402140)) = box26365_15_gram102_run0 := by decide +kernel

private theorem box26365_15_gram102_run : box26365_15_gram101_left.bind (run row26365Orientation.signs 9 0x7042a061a1867492a9629642a82132402140) = box26365_15_gram102_run0 :=
  box26365_15_gram102_run0_eq

private def box26365_15_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram102_run0 0 0 2 9 (-147884878191496) false).map Grid.toRows)
private def box26365_15_gram102_left : Option (Grid 12) := box26365_15_gram102_leftRows.map Grid.ofRows
private theorem box26365_15_gram102_left_eq : splitChild? row26365Orientation.signs box26365_15_gram102_run0 0 0 2 9 (-147884878191496) false = box26365_15_gram102_left := by decide +kernel

private def box26365_15_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram102_run0 0 0 2 9 (-147884878191496) true).map Grid.toRows)
private def box26365_15_gram102_right : Option (Grid 12) := box26365_15_gram102_rightRows.map Grid.ofRows
private theorem box26365_15_gram102_right_eq : splitChild? row26365Orientation.signs box26365_15_gram102_run0 0 0 2 9 (-147884878191496) true = box26365_15_gram102_right := by decide +kernel

private def box26365_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram102_left.bind (run row26365Orientation.signs 1 0x9072))).map Grid.toRows)
private def box26365_15_gram103_run0 : Option (Grid 12) := box26365_15_gram103_run0Rows.map Grid.ofRows
private theorem box26365_15_gram103_run0_eq : (box26365_15_gram102_left.bind (run row26365Orientation.signs 1 0x9072)) = box26365_15_gram103_run0 := by decide +kernel

private theorem box26365_15_gram103_run : box26365_15_gram102_left.bind (run row26365Orientation.signs 1 0x9072) = box26365_15_gram103_run0 :=
  box26365_15_gram103_run0_eq

private def box26365_15_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram103_run0 0 0 2 4 (-117208994901896) false).map Grid.toRows)
private def box26365_15_gram103_left : Option (Grid 12) := box26365_15_gram103_leftRows.map Grid.ofRows
private theorem box26365_15_gram103_left_eq : splitChild? row26365Orientation.signs box26365_15_gram103_run0 0 0 2 4 (-117208994901896) false = box26365_15_gram103_left := by decide +kernel

private def box26365_15_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram103_run0 0 0 2 4 (-117208994901896) true).map Grid.toRows)
private def box26365_15_gram103_right : Option (Grid 12) := box26365_15_gram103_rightRows.map Grid.ofRows
private theorem box26365_15_gram103_right_eq : splitChild? row26365Orientation.signs box26365_15_gram103_run0 0 0 2 4 (-117208994901896) true = box26365_15_gram103_right := by decide +kernel

private def box26365_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram103_left.bind (run row26365Orientation.signs 27 0xa953a251a297a386a18661945293a9537042a821a32153219140a386a165639493646593529374926392964290429132a26132402140))).map Grid.toRows)
private def box26365_15_gram104_run0 : Option (Grid 12) := box26365_15_gram104_run0Rows.map Grid.ofRows
private theorem box26365_15_gram104_run0_eq : (box26365_15_gram103_left.bind (run row26365Orientation.signs 27 0xa953a251a297a386a18661945293a9537042a821a32153219140a386a165639493646593529374926392964290429132a26132402140)) = box26365_15_gram104_run0 := by decide +kernel

private theorem box26365_15_gram104_run : box26365_15_gram103_left.bind (run row26365Orientation.signs 27 0xa953a251a297a386a18661945293a9537042a821a32153219140a386a165639493646593529374926392964290429132a26132402140) = box26365_15_gram104_run0 :=
  box26365_15_gram104_run0_eq

private def box26365_15_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram104_run0 0 0 2 9 (-150694604530494) false).map Grid.toRows)
private def box26365_15_gram104_left : Option (Grid 12) := box26365_15_gram104_leftRows.map Grid.ofRows
private theorem box26365_15_gram104_left_eq : splitChild? row26365Orientation.signs box26365_15_gram104_run0 0 0 2 9 (-150694604530494) false = box26365_15_gram104_left := by decide +kernel

private def box26365_15_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram104_run0 0 0 2 9 (-150694604530494) true).map Grid.toRows)
private def box26365_15_gram104_right : Option (Grid 12) := box26365_15_gram104_rightRows.map Grid.ofRows
private theorem box26365_15_gram104_right_eq : splitChild? row26365Orientation.signs box26365_15_gram104_run0 0 0 2 9 (-150694604530494) true = box26365_15_gram104_right := by decide +kernel

private def box26365_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram104_left.bind (run row26365Orientation.signs 32 0x81b77196b1a591a5a1956194b582b182a9628532b132b2718761a251b32153219140714085ba82b7a2977196a186b1a591a5a195219461747092a962b5328761a2519041a821b287b1a67196a18691a561745293a9628761a251532191407140a297a18671946194876493645293b6927692749263929072a9629642))).map Grid.toRows)
private def box26365_15_gram105_run0 : Option (Grid 12) := box26365_15_gram105_run0Rows.map Grid.ofRows
private theorem box26365_15_gram105_run0_eq : (box26365_15_gram104_left.bind (run row26365Orientation.signs 32 0x81b77196b1a591a5a1956194b582b182a9628532b132b2718761a251b32153219140714085ba82b7a2977196a186b1a591a5a195219461747092a962b5328761a2519041a821b287b1a67196a18691a561745293a9628761a251532191407140a297a18671946194876493645293b6927692749263929072a9629642)) = box26365_15_gram105_run0 := by decide +kernel

private def box26365_15_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram105_run0.bind (run row26365Orientation.signs 30 0x81b77196b1a591a5a1956194b582b182a9628532b132b2718761a251b32153219140714085ba82b7a2977196a186b1a591a5a195219461747092a962))).map Grid.toRows)
private def box26365_15_gram105_run32 : Option (Grid 12) := box26365_15_gram105_run32Rows.map Grid.ofRows
private theorem box26365_15_gram105_run32_eq : (box26365_15_gram105_run0.bind (run row26365Orientation.signs 30 0x81b77196b1a591a5a1956194b582b182a9628532b132b2718761a251b32153219140714085ba82b7a2977196a186b1a591a5a195219461747092a962)) = box26365_15_gram105_run32 := by decide +kernel

private theorem box26365_15_gram105_run : box26365_15_gram104_left.bind (run row26365Orientation.signs 62 0x81b77196b1a591a5a1956194b582b182a9628532b132b2718761a251b32153219140714085ba82b7a2977196a186b1a591a5a195219461747092a962b5328761a2519041a821b287b1a67196a18691a561745293a9628761a251532191407140a297a18671946194876493645293b6927692749263929072a9629642) = box26365_15_gram105_run32 :=
  run_from_eq row26365Orientation.signs 32 30 0x81b77196b1a591a5a1956194b582b182a9628532b132b2718761a251b32153219140714085ba82b7a2977196a186b1a591a5a195219461747092a962b5328761a2519041a821b287b1a67196a18691a561745293a9628761a251532191407140a297a18671946194876493645293b6927692749263929072a9629642 box26365_15_gram105_run0_eq (box26365_15_gram105_run32_eq)

def box26365_15_gram105 : Tree 12 := .close 62 0x81b77196b1a591a5a1956194b582b182a9628532b132b2718761a251b32153219140714085ba82b7a2977196a186b1a591a5a195219461747092a962b5328761a2519041a821b287b1a67196a18691a561745293a9628761a251532191407140a297a18671946194876493645293b6927692749263929072a9629642
private theorem box26365_15_gram105_checked : box26365_15_gram105.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram104_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram105_run (by decide +kernel)

private def box26365_15_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram104_right.bind (run row26365Orientation.signs 32 0x832132402140321082a681a6a296a19561942194a953a962a2519341a82153219140a297a18691a5a395619421945293a953a962a2519041a32153219140a297a386a18691a5639461949364529363929072a9629642))).map Grid.toRows)
private def box26365_15_gram106_run0 : Option (Grid 12) := box26365_15_gram106_run0Rows.map Grid.ofRows
private theorem box26365_15_gram106_run0_eq : (box26365_15_gram104_right.bind (run row26365Orientation.signs 32 0x832132402140321082a681a6a296a19561942194a953a962a2519341a82153219140a297a18691a5a395619421945293a953a962a2519041a32153219140a297a386a18691a5639461949364529363929072a9629642)) = box26365_15_gram106_run0 := by decide +kernel

private def box26365_15_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram106_run0.bind (run row26365Orientation.signs 11 0x832132402140321082a681a6a296a19561942194a953))).map Grid.toRows)
private def box26365_15_gram106_run32 : Option (Grid 12) := box26365_15_gram106_run32Rows.map Grid.ofRows
private theorem box26365_15_gram106_run32_eq : (box26365_15_gram106_run0.bind (run row26365Orientation.signs 11 0x832132402140321082a681a6a296a19561942194a953)) = box26365_15_gram106_run32 := by decide +kernel

private theorem box26365_15_gram106_run : box26365_15_gram104_right.bind (run row26365Orientation.signs 43 0x832132402140321082a681a6a296a19561942194a953a962a2519341a82153219140a297a18691a5a395619421945293a953a962a2519041a32153219140a297a386a18691a5639461949364529363929072a9629642) = box26365_15_gram106_run32 :=
  run_from_eq row26365Orientation.signs 32 11 0x832132402140321082a681a6a296a19561942194a953a962a2519341a82153219140a297a18691a5a395619421945293a953a962a2519041a32153219140a297a386a18691a5639461949364529363929072a9629642 box26365_15_gram106_run0_eq (box26365_15_gram106_run32_eq)

def box26365_15_gram106 : Tree 12 := .close 43 0x832132402140321082a681a6a296a19561942194a953a962a2519341a82153219140a297a18691a5a395619421945293a953a962a2519041a32153219140a297a386a18691a5639461949364529363929072a9629642
private theorem box26365_15_gram106_checked : box26365_15_gram106.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram104_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram106_run (by decide +kernel)

def box26365_15_gram104 : Tree 12 := .split 27 0xa953a251a297a386a18661945293a9537042a821a32153219140a386a165639493646593529374926392964290429132a26132402140 2 9 (-150694604530494) box26365_15_gram105 box26365_15_gram106
private theorem box26365_15_gram104_checked : box26365_15_gram104.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram103_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram104_run box26365_15_gram104_left_eq box26365_15_gram104_right_eq box26365_15_gram105_checked box26365_15_gram106_checked

private theorem box26365_15_gram107_run : box26365_15_gram103_right.bind (run row26365Orientation.signs 0 0x0) = box26365_15_gram103_right :=
  run_from_zero row26365Orientation.signs 0 box26365_15_gram103_right

private def box26365_15_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram103_right 0 0 2 9 (-150694604530494) false).map Grid.toRows)
private def box26365_15_gram107_left : Option (Grid 12) := box26365_15_gram107_leftRows.map Grid.ofRows
private theorem box26365_15_gram107_left_eq : splitChild? row26365Orientation.signs box26365_15_gram103_right 0 0 2 9 (-150694604530494) false = box26365_15_gram107_left := by decide +kernel

private def box26365_15_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram103_right 0 0 2 9 (-150694604530494) true).map Grid.toRows)
private def box26365_15_gram107_right : Option (Grid 12) := box26365_15_gram107_rightRows.map Grid.ofRows
private theorem box26365_15_gram107_right_eq : splitChild? row26365Orientation.signs box26365_15_gram103_right 0 0 2 9 (-150694604530494) true = box26365_15_gram107_right := by decide +kernel

private def box26365_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram107_left.bind (run row26365Orientation.signs 11 0xa297a165719491409130659374926392907296429042))).map Grid.toRows)
private def box26365_15_gram108_run0 : Option (Grid 12) := box26365_15_gram108_run0Rows.map Grid.ofRows
private theorem box26365_15_gram108_run0_eq : (box26365_15_gram107_left.bind (run row26365Orientation.signs 11 0xa297a165719491409130659374926392907296429042)) = box26365_15_gram108_run0 := by decide +kernel

private theorem box26365_15_gram108_run : box26365_15_gram107_left.bind (run row26365Orientation.signs 11 0xa297a165719491409130659374926392907296429042) = box26365_15_gram108_run0 :=
  box26365_15_gram108_run0_eq

private def box26365_15_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram108_run0 0 0 2 4 (-115380755378664) false).map Grid.toRows)
private def box26365_15_gram108_left : Option (Grid 12) := box26365_15_gram108_leftRows.map Grid.ofRows
private theorem box26365_15_gram108_left_eq : splitChild? row26365Orientation.signs box26365_15_gram108_run0 0 0 2 4 (-115380755378664) false = box26365_15_gram108_left := by decide +kernel

private def box26365_15_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram108_run0 0 0 2 4 (-115380755378664) true).map Grid.toRows)
private def box26365_15_gram108_right : Option (Grid 12) := box26365_15_gram108_rightRows.map Grid.ofRows
private theorem box26365_15_gram108_right_eq : splitChild? row26365Orientation.signs box26365_15_gram108_run0 0 0 2 4 (-115380755378664) true = box26365_15_gram108_right := by decide +kernel

private def box26365_15_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram108_left.bind (run row26365Orientation.signs 32 0x85212140813085ba82b780a6a0762194529370926092b5829042b532a8618761a06193419041a8218521532185ba82b7a297b387b287719691a5a16561745293a962b53265a18761a251a8215321714082b7a297b287a186617487645293a953764271427042a32153217140a386a1869364736452938043749263929642764270428432a82132402140))).map Grid.toRows)
private def box26365_15_gram109_run0 : Option (Grid 12) := box26365_15_gram109_run0Rows.map Grid.ofRows
private theorem box26365_15_gram109_run0_eq : (box26365_15_gram108_left.bind (run row26365Orientation.signs 32 0x85212140813085ba82b780a6a0762194529370926092b5829042b532a8618761a06193419041a8218521532185ba82b7a297b387b287719691a5a16561745293a962b53265a18761a251a8215321714082b7a297b287a186617487645293a953764271427042a32153217140a386a1869364736452938043749263929642764270428432a82132402140)) = box26365_15_gram109_run0 := by decide +kernel

private def box26365_15_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram109_run0.bind (run row26365Orientation.signs 32 0x85212140813085ba82b780a6a0762194529370926092b5829042b532a8618761a06193419041a8218521532185ba82b7a297b387b287719691a5a16561745293a962b53265a18761a251))).map Grid.toRows)
private def box26365_15_gram109_run32 : Option (Grid 12) := box26365_15_gram109_run32Rows.map Grid.ofRows
private theorem box26365_15_gram109_run32_eq : (box26365_15_gram109_run0.bind (run row26365Orientation.signs 32 0x85212140813085ba82b780a6a0762194529370926092b5829042b532a8618761a06193419041a8218521532185ba82b7a297b387b287719691a5a16561745293a962b53265a18761a251)) = box26365_15_gram109_run32 := by decide +kernel

private def box26365_15_gram109_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram109_run32.bind (run row26365Orientation.signs 5 0x85212140813085ba82b7))).map Grid.toRows)
private def box26365_15_gram109_run64 : Option (Grid 12) := box26365_15_gram109_run64Rows.map Grid.ofRows
private theorem box26365_15_gram109_run64_eq : (box26365_15_gram109_run32.bind (run row26365Orientation.signs 5 0x85212140813085ba82b7)) = box26365_15_gram109_run64 := by decide +kernel

private theorem box26365_15_gram109_run : box26365_15_gram108_left.bind (run row26365Orientation.signs 69 0x85212140813085ba82b780a6a0762194529370926092b5829042b532a8618761a06193419041a8218521532185ba82b7a297b387b287719691a5a16561745293a962b53265a18761a251a8215321714082b7a297b287a186617487645293a953764271427042a32153217140a386a1869364736452938043749263929642764270428432a82132402140) = box26365_15_gram109_run64 :=
  run_from_eq row26365Orientation.signs 32 37 0x85212140813085ba82b780a6a0762194529370926092b5829042b532a8618761a06193419041a8218521532185ba82b7a297b387b287719691a5a16561745293a962b53265a18761a251a8215321714082b7a297b287a186617487645293a953764271427042a32153217140a386a1869364736452938043749263929642764270428432a82132402140 box26365_15_gram109_run0_eq (run_from_eq row26365Orientation.signs 32 5 0x85212140813085ba82b780a6a0762194529370926092b5829042b532a8618761a06193419041a8218521532185ba82b7a297b387b287719691a5a16561745293a962b53265a18761a251 box26365_15_gram109_run32_eq (box26365_15_gram109_run64_eq))

def box26365_15_gram109 : Tree 12 := .close 69 0x85212140813085ba82b780a6a0762194529370926092b5829042b532a8618761a06193419041a8218521532185ba82b7a297b387b287719691a5a16561745293a962b53265a18761a251a8215321714082b7a297b287a186617487645293a953764271427042a32153217140a386a1869364736452938043749263929642764270428432a82132402140
private theorem box26365_15_gram109_checked : box26365_15_gram109.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram108_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram109_run (by decide +kernel)

private def box26365_15_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram108_right.bind (run row26365Orientation.signs 16 0xa165659365a153212160934063406140a186619460945293964290426042a821))).map Grid.toRows)
private def box26365_15_gram110_run0 : Option (Grid 12) := box26365_15_gram110_run0Rows.map Grid.ofRows
private theorem box26365_15_gram110_run0_eq : (box26365_15_gram108_right.bind (run row26365Orientation.signs 16 0xa165659365a153212160934063406140a186619460945293964290426042a821)) = box26365_15_gram110_run0 := by decide +kernel

private theorem box26365_15_gram110_run : box26365_15_gram108_right.bind (run row26365Orientation.signs 16 0xa165659365a153212160934063406140a186619460945293964290426042a821) = box26365_15_gram110_run0 :=
  box26365_15_gram110_run0_eq

def box26365_15_gram110 : Tree 12 := .close 16 0xa165659365a153212160934063406140a186619460945293964290426042a821
private theorem box26365_15_gram110_checked : box26365_15_gram110.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram108_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram110_run (by decide +kernel)

def box26365_15_gram108 : Tree 12 := .split 11 0xa297a165719491409130659374926392907296429042 2 4 (-115380755378664) box26365_15_gram109 box26365_15_gram110
private theorem box26365_15_gram108_checked : box26365_15_gram108.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram107_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram108_run box26365_15_gram108_left_eq box26365_15_gram108_right_eq box26365_15_gram109_checked box26365_15_gram110_checked

private def box26365_15_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram107_right.bind (run row26365Orientation.signs 22 0xa2975293a953a386a186719461949364a821a32153219140a297a16563946593529374926392907296429132))).map Grid.toRows)
private def box26365_15_gram111_run0 : Option (Grid 12) := box26365_15_gram111_run0Rows.map Grid.ofRows
private theorem box26365_15_gram111_run0_eq : (box26365_15_gram107_right.bind (run row26365Orientation.signs 22 0xa2975293a953a386a186719461949364a821a32153219140a297a16563946593529374926392907296429132)) = box26365_15_gram111_run0 := by decide +kernel

private theorem box26365_15_gram111_run : box26365_15_gram107_right.bind (run row26365Orientation.signs 22 0xa2975293a953a386a186719461949364a821a32153219140a297a16563946593529374926392907296429132) = box26365_15_gram111_run0 :=
  box26365_15_gram111_run0_eq

private def box26365_15_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram111_run0 0 0 2 4 (-115380755378664) false).map Grid.toRows)
private def box26365_15_gram111_left : Option (Grid 12) := box26365_15_gram111_leftRows.map Grid.ofRows
private theorem box26365_15_gram111_left_eq : splitChild? row26365Orientation.signs box26365_15_gram111_run0 0 0 2 4 (-115380755378664) false = box26365_15_gram111_left := by decide +kernel

private def box26365_15_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram111_run0 0 0 2 4 (-115380755378664) true).map Grid.toRows)
private def box26365_15_gram111_right : Option (Grid 12) := box26365_15_gram111_rightRows.map Grid.ofRows
private theorem box26365_15_gram111_right_eq : splitChild? row26365Orientation.signs box26365_15_gram111_run0 0 0 2 4 (-115380755378664) true = box26365_15_gram111_right := by decide +kernel

private def box26365_15_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram111_left.bind (run row26365Orientation.signs 32 0x8321324021408130321082b781a680a6a076a1956194219470926092a96290428761a25190419140a2977196a18691a5219461745293a953a9627642a2519041a32153217140a297a386a18691a5a1656394617493645293a953a0438043769274926392a962964271427042843265a1a251a321532132402140))).map Grid.toRows)
private def box26365_15_gram112_run0 : Option (Grid 12) := box26365_15_gram112_run0Rows.map Grid.ofRows
private theorem box26365_15_gram112_run0_eq : (box26365_15_gram111_left.bind (run row26365Orientation.signs 32 0x8321324021408130321082b781a680a6a076a1956194219470926092a96290428761a25190419140a2977196a18691a5219461745293a953a9627642a2519041a32153217140a297a386a18691a5a1656394617493645293a953a0438043769274926392a962964271427042843265a1a251a321532132402140)) = box26365_15_gram112_run0 := by decide +kernel

private def box26365_15_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram112_run0.bind (run row26365Orientation.signs 29 0x8321324021408130321082b781a680a6a076a1956194219470926092a96290428761a25190419140a2977196a18691a5219461745293a953a962))).map Grid.toRows)
private def box26365_15_gram112_run32 : Option (Grid 12) := box26365_15_gram112_run32Rows.map Grid.ofRows
private theorem box26365_15_gram112_run32_eq : (box26365_15_gram112_run0.bind (run row26365Orientation.signs 29 0x8321324021408130321082b781a680a6a076a1956194219470926092a96290428761a25190419140a2977196a18691a5219461745293a953a962)) = box26365_15_gram112_run32 := by decide +kernel

private theorem box26365_15_gram112_run : box26365_15_gram111_left.bind (run row26365Orientation.signs 61 0x8321324021408130321082b781a680a6a076a1956194219470926092a96290428761a25190419140a2977196a18691a5219461745293a953a9627642a2519041a32153217140a297a386a18691a5a1656394617493645293a953a0438043769274926392a962964271427042843265a1a251a321532132402140) = box26365_15_gram112_run32 :=
  run_from_eq row26365Orientation.signs 32 29 0x8321324021408130321082b781a680a6a076a1956194219470926092a96290428761a25190419140a2977196a18691a5219461745293a953a9627642a2519041a32153217140a297a386a18691a5a1656394617493645293a953a0438043769274926392a962964271427042843265a1a251a321532132402140 box26365_15_gram112_run0_eq (box26365_15_gram112_run32_eq)

def box26365_15_gram112 : Tree 12 := .close 61 0x8321324021408130321082b781a680a6a076a1956194219470926092a96290428761a25190419140a2977196a18691a5219461745293a953a9627642a2519041a32153217140a297a386a18691a5a1656394617493645293a953a0438043769274926392a962964271427042843265a1a251a321532132402140
private theorem box26365_15_gram112_checked : box26365_15_gram112.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram111_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram112_run (by decide +kernel)

private def box26365_15_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram111_right.bind (run row26365Orientation.signs 15 0x209770929042904191a5a962a251a1866174714071947692749296427042))).map Grid.toRows)
private def box26365_15_gram113_run0 : Option (Grid 12) := box26365_15_gram113_run0Rows.map Grid.ofRows
private theorem box26365_15_gram113_run0_eq : (box26365_15_gram111_right.bind (run row26365Orientation.signs 15 0x209770929042904191a5a962a251a1866174714071947692749296427042)) = box26365_15_gram113_run0 := by decide +kernel

private theorem box26365_15_gram113_run : box26365_15_gram111_right.bind (run row26365Orientation.signs 15 0x209770929042904191a5a962a251a1866174714071947692749296427042) = box26365_15_gram113_run0 :=
  box26365_15_gram113_run0_eq

def box26365_15_gram113 : Tree 12 := .close 15 0x209770929042904191a5a962a251a1866174714071947692749296427042
private theorem box26365_15_gram113_checked : box26365_15_gram113.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram111_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram113_run (by decide +kernel)

def box26365_15_gram111 : Tree 12 := .split 22 0xa2975293a953a386a186719461949364a821a32153219140a297a16563946593529374926392907296429132 2 4 (-115380755378664) box26365_15_gram112 box26365_15_gram113
private theorem box26365_15_gram111_checked : box26365_15_gram111.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram107_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram111_run box26365_15_gram111_left_eq box26365_15_gram111_right_eq box26365_15_gram112_checked box26365_15_gram113_checked

def box26365_15_gram107 : Tree 12 := .split 0 0x0 2 9 (-150694604530494) box26365_15_gram108 box26365_15_gram111
private theorem box26365_15_gram107_checked : box26365_15_gram107.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram103_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram107_run box26365_15_gram107_left_eq box26365_15_gram107_right_eq box26365_15_gram108_checked box26365_15_gram111_checked

def box26365_15_gram103 : Tree 12 := .split 1 0x9072 2 4 (-117208994901896) box26365_15_gram104 box26365_15_gram107
private theorem box26365_15_gram103_checked : box26365_15_gram103.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram102_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram103_run box26365_15_gram103_left_eq box26365_15_gram103_right_eq box26365_15_gram104_checked box26365_15_gram107_checked

private def box26365_15_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram102_right.bind (run row26365Orientation.signs 13 0xa2975321529353219140a386a165659352936392907296429132))).map Grid.toRows)
private def box26365_15_gram114_run0 : Option (Grid 12) := box26365_15_gram114_run0Rows.map Grid.ofRows
private theorem box26365_15_gram114_run0_eq : (box26365_15_gram102_right.bind (run row26365Orientation.signs 13 0xa2975321529353219140a386a165659352936392907296429132)) = box26365_15_gram114_run0 := by decide +kernel

private theorem box26365_15_gram114_run : box26365_15_gram102_right.bind (run row26365Orientation.signs 13 0xa2975321529353219140a386a165659352936392907296429132) = box26365_15_gram114_run0 :=
  box26365_15_gram114_run0_eq

private def box26365_15_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram114_run0 0 0 2 4 (-117208994901896) false).map Grid.toRows)
private def box26365_15_gram114_left : Option (Grid 12) := box26365_15_gram114_leftRows.map Grid.ofRows
private theorem box26365_15_gram114_left_eq : splitChild? row26365Orientation.signs box26365_15_gram114_run0 0 0 2 4 (-117208994901896) false = box26365_15_gram114_left := by decide +kernel

private def box26365_15_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram114_run0 0 0 2 4 (-117208994901896) true).map Grid.toRows)
private def box26365_15_gram114_right : Option (Grid 12) := box26365_15_gram114_rightRows.map Grid.ofRows
private theorem box26365_15_gram114_right_eq : splitChild? row26365Orientation.signs box26365_15_gram114_run0 0 0 2 4 (-117208994901896) true = box26365_15_gram114_right := by decide +kernel

private def box26365_15_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram114_left.bind (run row26365Orientation.signs 32 0xa186a19561948143a962a25184609140a18661942194609290429041a29791a5a953a962a251a297a386a186639461945293a9538043a96296428432a821a321532132402140))).map Grid.toRows)
private def box26365_15_gram115_run0 : Option (Grid 12) := box26365_15_gram115_run0Rows.map Grid.ofRows
private theorem box26365_15_gram115_run0_eq : (box26365_15_gram114_left.bind (run row26365Orientation.signs 32 0xa186a19561948143a962a25184609140a18661942194609290429041a29791a5a953a962a251a297a386a186639461945293a9538043a96296428432a821a321532132402140)) = box26365_15_gram115_run0 := by decide +kernel

private def box26365_15_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram115_run0.bind (run row26365Orientation.signs 3 0xa186a1956194))).map Grid.toRows)
private def box26365_15_gram115_run32 : Option (Grid 12) := box26365_15_gram115_run32Rows.map Grid.ofRows
private theorem box26365_15_gram115_run32_eq : (box26365_15_gram115_run0.bind (run row26365Orientation.signs 3 0xa186a1956194)) = box26365_15_gram115_run32 := by decide +kernel

private theorem box26365_15_gram115_run : box26365_15_gram114_left.bind (run row26365Orientation.signs 35 0xa186a19561948143a962a25184609140a18661942194609290429041a29791a5a953a962a251a297a386a186639461945293a9538043a96296428432a821a321532132402140) = box26365_15_gram115_run32 :=
  run_from_eq row26365Orientation.signs 32 3 0xa186a19561948143a962a25184609140a18661942194609290429041a29791a5a953a962a251a297a386a186639461945293a9538043a96296428432a821a321532132402140 box26365_15_gram115_run0_eq (box26365_15_gram115_run32_eq)

def box26365_15_gram115 : Tree 12 := .close 35 0xa186a19561948143a962a25184609140a18661942194609290429041a29791a5a953a962a251a297a386a186639461945293a9538043a96296428432a821a321532132402140
private theorem box26365_15_gram115_checked : box26365_15_gram115.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram114_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram115_run (by decide +kernel)

private def box26365_15_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram114_right.bind (run row26365Orientation.signs 6 0xa821a297a953a321a3866394))).map Grid.toRows)
private def box26365_15_gram116_run0 : Option (Grid 12) := box26365_15_gram116_run0Rows.map Grid.ofRows
private theorem box26365_15_gram116_run0_eq : (box26365_15_gram114_right.bind (run row26365Orientation.signs 6 0xa821a297a953a321a3866394)) = box26365_15_gram116_run0 := by decide +kernel

private theorem box26365_15_gram116_run : box26365_15_gram114_right.bind (run row26365Orientation.signs 6 0xa821a297a953a321a3866394) = box26365_15_gram116_run0 :=
  box26365_15_gram116_run0_eq

private def box26365_15_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram116_run0 0 0 2 9 (-145075151852499) false).map Grid.toRows)
private def box26365_15_gram116_left : Option (Grid 12) := box26365_15_gram116_leftRows.map Grid.ofRows
private theorem box26365_15_gram116_left_eq : splitChild? row26365Orientation.signs box26365_15_gram116_run0 0 0 2 9 (-145075151852499) false = box26365_15_gram116_left := by decide +kernel

private def box26365_15_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram116_run0 0 0 2 9 (-145075151852499) true).map Grid.toRows)
private def box26365_15_gram116_right : Option (Grid 12) := box26365_15_gram116_rightRows.map Grid.ofRows
private theorem box26365_15_gram116_right_eq : splitChild? row26365Orientation.signs box26365_15_gram116_run0 0 0 2 9 (-145075151852499) true = box26365_15_gram116_right := by decide +kernel

private def box26365_15_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram116_left.bind (run row26365Orientation.signs 32 0x80b4b074b4838463b382b472b372b2713290846093407340634071402140742082b7b1a680a6a186a076b1a5a1952194617470926092a9629042b5328761a251904153219140a297b2877196a18691a52194617473645293a953a9628761a251904153217140a18691a57194619421945293a0437092a96290415321a29791a5a962a251a297a186619493645293a9536392a32153219140a386a186a276a165639461948764936465935293b69276927492639290729642))).map Grid.toRows)
private def box26365_15_gram117_run0 : Option (Grid 12) := box26365_15_gram117_run0Rows.map Grid.ofRows
private theorem box26365_15_gram117_run0_eq : (box26365_15_gram116_left.bind (run row26365Orientation.signs 32 0x80b4b074b4838463b382b472b372b2713290846093407340634071402140742082b7b1a680a6a186a076b1a5a1952194617470926092a9629042b5328761a251904153219140a297b2877196a18691a52194617473645293a953a9628761a251904153217140a18691a57194619421945293a0437092a96290415321a29791a5a962a251a297a186619493645293a9536392a32153219140a386a186a276a165639461948764936465935293b69276927492639290729642)) = box26365_15_gram117_run0 := by decide +kernel

private def box26365_15_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram117_run0.bind (run row26365Orientation.signs 32 0x80b4b074b4838463b382b472b372b2713290846093407340634071402140742082b7b1a680a6a186a076b1a5a1952194617470926092a9629042b5328761a251904153219140a297b2877196a18691a52194617473645293a953a9628761a251904153217140a18691a57194619421945293a0437092a962))).map Grid.toRows)
private def box26365_15_gram117_run32 : Option (Grid 12) := box26365_15_gram117_run32Rows.map Grid.ofRows
private theorem box26365_15_gram117_run32_eq : (box26365_15_gram117_run0.bind (run row26365Orientation.signs 32 0x80b4b074b4838463b382b472b372b2713290846093407340634071402140742082b7b1a680a6a186a076b1a5a1952194617470926092a9629042b5328761a251904153219140a297b2877196a18691a52194617473645293a953a9628761a251904153217140a18691a57194619421945293a0437092a962)) = box26365_15_gram117_run32 := by decide +kernel

private def box26365_15_gram117_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram117_run32.bind (run row26365Orientation.signs 28 0x80b4b074b4838463b382b472b372b2713290846093407340634071402140742082b7b1a680a6a186a076b1a5a1952194617470926092a962))).map Grid.toRows)
private def box26365_15_gram117_run64 : Option (Grid 12) := box26365_15_gram117_run64Rows.map Grid.ofRows
private theorem box26365_15_gram117_run64_eq : (box26365_15_gram117_run32.bind (run row26365Orientation.signs 28 0x80b4b074b4838463b382b472b372b2713290846093407340634071402140742082b7b1a680a6a186a076b1a5a1952194617470926092a962)) = box26365_15_gram117_run64 := by decide +kernel

private theorem box26365_15_gram117_run : box26365_15_gram116_left.bind (run row26365Orientation.signs 92 0x80b4b074b4838463b382b472b372b2713290846093407340634071402140742082b7b1a680a6a186a076b1a5a1952194617470926092a9629042b5328761a251904153219140a297b2877196a18691a52194617473645293a953a9628761a251904153217140a18691a57194619421945293a0437092a96290415321a29791a5a962a251a297a186619493645293a9536392a32153219140a386a186a276a165639461948764936465935293b69276927492639290729642) = box26365_15_gram117_run64 :=
  run_from_eq row26365Orientation.signs 32 60 0x80b4b074b4838463b382b472b372b2713290846093407340634071402140742082b7b1a680a6a186a076b1a5a1952194617470926092a9629042b5328761a251904153219140a297b2877196a18691a52194617473645293a953a9628761a251904153217140a18691a57194619421945293a0437092a96290415321a29791a5a962a251a297a186619493645293a9536392a32153219140a386a186a276a165639461948764936465935293b69276927492639290729642 box26365_15_gram117_run0_eq (run_from_eq row26365Orientation.signs 32 28 0x80b4b074b4838463b382b472b372b2713290846093407340634071402140742082b7b1a680a6a186a076b1a5a1952194617470926092a9629042b5328761a251904153219140a297b2877196a18691a52194617473645293a953a9628761a251904153217140a18691a57194619421945293a0437092a962 box26365_15_gram117_run32_eq (box26365_15_gram117_run64_eq))

def box26365_15_gram117 : Tree 12 := .close 92 0x80b4b074b4838463b382b472b372b2713290846093407340634071402140742082b7b1a680a6a186a076b1a5a1952194617470926092a9629042b5328761a251904153219140a297b2877196a18691a52194617473645293a953a9628761a251904153217140a18691a57194619421945293a0437092a96290415321a29791a5a962a251a297a186619493645293a9536392a32153219140a386a186a276a165639461948764936465935293b69276927492639290729642
private theorem box26365_15_gram117_checked : box26365_15_gram117.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram116_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram117_run (by decide +kernel)

private def box26365_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram116_right.bind (run row26365Orientation.signs 22 0xa195a9609140a186a0766194a0437092609290429041a32191a5a962a251a186a27661945293769290729642))).map Grid.toRows)
private def box26365_15_gram118_run0 : Option (Grid 12) := box26365_15_gram118_run0Rows.map Grid.ofRows
private theorem box26365_15_gram118_run0_eq : (box26365_15_gram116_right.bind (run row26365Orientation.signs 22 0xa195a9609140a186a0766194a0437092609290429041a32191a5a962a251a186a27661945293769290729642)) = box26365_15_gram118_run0 := by decide +kernel

private theorem box26365_15_gram118_run : box26365_15_gram116_right.bind (run row26365Orientation.signs 22 0xa195a9609140a186a0766194a0437092609290429041a32191a5a962a251a186a27661945293769290729642) = box26365_15_gram118_run0 :=
  box26365_15_gram118_run0_eq

def box26365_15_gram118 : Tree 12 := .close 22 0xa195a9609140a186a0766194a0437092609290429041a32191a5a962a251a186a27661945293769290729642
private theorem box26365_15_gram118_checked : box26365_15_gram118.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram116_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram118_run (by decide +kernel)

def box26365_15_gram116 : Tree 12 := .split 6 0xa821a297a953a321a3866394 2 9 (-145075151852499) box26365_15_gram117 box26365_15_gram118
private theorem box26365_15_gram116_checked : box26365_15_gram116.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram114_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram116_run box26365_15_gram116_left_eq box26365_15_gram116_right_eq box26365_15_gram117_checked box26365_15_gram118_checked

def box26365_15_gram114 : Tree 12 := .split 13 0xa2975321529353219140a386a165659352936392907296429132 2 4 (-117208994901896) box26365_15_gram115 box26365_15_gram116
private theorem box26365_15_gram114_checked : box26365_15_gram114.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram102_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram114_run box26365_15_gram114_left_eq box26365_15_gram114_right_eq box26365_15_gram115_checked box26365_15_gram116_checked

def box26365_15_gram102 : Tree 12 := .split 9 0x7042a061a1867492a9629642a82132402140 2 9 (-147884878191496) box26365_15_gram103 box26365_15_gram114
private theorem box26365_15_gram102_checked : box26365_15_gram102.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram101_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram102_run box26365_15_gram102_left_eq box26365_15_gram102_right_eq box26365_15_gram103_checked box26365_15_gram114_checked

private def box26365_15_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram101_right.bind (run row26365Orientation.signs 2 0x70427492))).map Grid.toRows)
private def box26365_15_gram119_run0 : Option (Grid 12) := box26365_15_gram119_run0Rows.map Grid.ofRows
private theorem box26365_15_gram119_run0_eq : (box26365_15_gram101_right.bind (run row26365Orientation.signs 2 0x70427492)) = box26365_15_gram119_run0 := by decide +kernel

private theorem box26365_15_gram119_run : box26365_15_gram101_right.bind (run row26365Orientation.signs 2 0x70427492) = box26365_15_gram119_run0 :=
  box26365_15_gram119_run0_eq

private def box26365_15_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram119_run0 0 0 2 9 (-147884878191496) false).map Grid.toRows)
private def box26365_15_gram119_left : Option (Grid 12) := box26365_15_gram119_leftRows.map Grid.ofRows
private theorem box26365_15_gram119_left_eq : splitChild? row26365Orientation.signs box26365_15_gram119_run0 0 0 2 9 (-147884878191496) false = box26365_15_gram119_left := by decide +kernel

private def box26365_15_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram119_run0 0 0 2 9 (-147884878191496) true).map Grid.toRows)
private def box26365_15_gram119_right : Option (Grid 12) := box26365_15_gram119_rightRows.map Grid.ofRows
private theorem box26365_15_gram119_right_eq : splitChild? row26365Orientation.signs box26365_15_gram119_run0 0 0 2 9 (-147884878191496) true = box26365_15_gram119_right := by decide +kernel

private def box26365_15_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram119_left.bind (run row26365Orientation.signs 7 0x9072a8427042a2977492a9629642))).map Grid.toRows)
private def box26365_15_gram120_run0 : Option (Grid 12) := box26365_15_gram120_run0Rows.map Grid.ofRows
private theorem box26365_15_gram120_run0_eq : (box26365_15_gram119_left.bind (run row26365Orientation.signs 7 0x9072a8427042a2977492a9629642)) = box26365_15_gram120_run0 := by decide +kernel

private theorem box26365_15_gram120_run : box26365_15_gram119_left.bind (run row26365Orientation.signs 7 0x9072a8427042a2977492a9629642) = box26365_15_gram120_run0 :=
  box26365_15_gram120_run0_eq

private def box26365_15_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram120_run0 0 0 2 4 (-109896036808968) false).map Grid.toRows)
private def box26365_15_gram120_left : Option (Grid 12) := box26365_15_gram120_leftRows.map Grid.ofRows
private theorem box26365_15_gram120_left_eq : splitChild? row26365Orientation.signs box26365_15_gram120_run0 0 0 2 4 (-109896036808968) false = box26365_15_gram120_left := by decide +kernel

private def box26365_15_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram120_run0 0 0 2 4 (-109896036808968) true).map Grid.toRows)
private def box26365_15_gram120_right : Option (Grid 12) := box26365_15_gram120_rightRows.map Grid.ofRows
private theorem box26365_15_gram120_right_eq : splitChild? row26365Orientation.signs box26365_15_gram120_run0 0 0 2 4 (-109896036808968) true = box26365_15_gram120_right := by decide +kernel

private def box26365_15_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram120_left.bind (run row26365Orientation.signs 15 0x61a5659353212160934063406140a1866394609452939642904260423240))).map Grid.toRows)
private def box26365_15_gram121_run0 : Option (Grid 12) := box26365_15_gram121_run0Rows.map Grid.ofRows
private theorem box26365_15_gram121_run0_eq : (box26365_15_gram120_left.bind (run row26365Orientation.signs 15 0x61a5659353212160934063406140a1866394609452939642904260423240)) = box26365_15_gram121_run0 := by decide +kernel

private theorem box26365_15_gram121_run : box26365_15_gram120_left.bind (run row26365Orientation.signs 15 0x61a5659353212160934063406140a1866394609452939642904260423240) = box26365_15_gram121_run0 :=
  box26365_15_gram121_run0_eq

def box26365_15_gram121 : Tree 12 := .close 15 0x61a5659353212160934063406140a1866394609452939642904260423240
private theorem box26365_15_gram121_checked : box26365_15_gram121.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram120_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram121_run (by decide +kernel)

private def box26365_15_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram120_right.bind (run row26365Orientation.signs 12 0x61a5659353919340634091409130a1866394609496429042))).map Grid.toRows)
private def box26365_15_gram122_run0 : Option (Grid 12) := box26365_15_gram122_run0Rows.map Grid.ofRows
private theorem box26365_15_gram122_run0_eq : (box26365_15_gram120_right.bind (run row26365Orientation.signs 12 0x61a5659353919340634091409130a1866394609496429042)) = box26365_15_gram122_run0 := by decide +kernel

private theorem box26365_15_gram122_run : box26365_15_gram120_right.bind (run row26365Orientation.signs 12 0x61a5659353919340634091409130a1866394609496429042) = box26365_15_gram122_run0 :=
  box26365_15_gram122_run0_eq

def box26365_15_gram122 : Tree 12 := .close 12 0x61a5659353919340634091409130a1866394609496429042
private theorem box26365_15_gram122_checked : box26365_15_gram122.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram120_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram122_run (by decide +kernel)

def box26365_15_gram120 : Tree 12 := .split 7 0x9072a8427042a2977492a9629642 2 4 (-109896036808968) box26365_15_gram121 box26365_15_gram122
private theorem box26365_15_gram120_checked : box26365_15_gram120.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram119_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram120_run box26365_15_gram120_left_eq box26365_15_gram120_right_eq box26365_15_gram121_checked box26365_15_gram122_checked

private def box26365_15_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram119_right.bind (run row26365Orientation.signs 7 0x9140913090729041913070929072))).map Grid.toRows)
private def box26365_15_gram123_run0 : Option (Grid 12) := box26365_15_gram123_run0Rows.map Grid.ofRows
private theorem box26365_15_gram123_run0_eq : (box26365_15_gram119_right.bind (run row26365Orientation.signs 7 0x9140913090729041913070929072)) = box26365_15_gram123_run0 := by decide +kernel

private theorem box26365_15_gram123_run : box26365_15_gram119_right.bind (run row26365Orientation.signs 7 0x9140913090729041913070929072) = box26365_15_gram123_run0 :=
  box26365_15_gram123_run0_eq

private def box26365_15_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram123_run0 0 0 2 4 (-109896036808968) false).map Grid.toRows)
private def box26365_15_gram123_left : Option (Grid 12) := box26365_15_gram123_leftRows.map Grid.ofRows
private theorem box26365_15_gram123_left_eq : splitChild? row26365Orientation.signs box26365_15_gram123_run0 0 0 2 4 (-109896036808968) false = box26365_15_gram123_left := by decide +kernel

private def box26365_15_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram123_run0 0 0 2 4 (-109896036808968) true).map Grid.toRows)
private def box26365_15_gram123_right : Option (Grid 12) := box26365_15_gram123_rightRows.map Grid.ofRows
private theorem box26365_15_gram123_right_eq : splitChild? row26365Orientation.signs box26365_15_gram123_run0 0 0 2 4 (-109896036808968) true = box26365_15_gram123_right := by decide +kernel

private def box26365_15_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram123_left.bind (run row26365Orientation.signs 13 0xa297a951a2615321a186a1656593529363929642a82132402140))).map Grid.toRows)
private def box26365_15_gram124_run0 : Option (Grid 12) := box26365_15_gram124_run0Rows.map Grid.ofRows
private theorem box26365_15_gram124_run0_eq : (box26365_15_gram123_left.bind (run row26365Orientation.signs 13 0xa297a951a2615321a186a1656593529363929642a82132402140)) = box26365_15_gram124_run0 := by decide +kernel

private theorem box26365_15_gram124_run : box26365_15_gram123_left.bind (run row26365Orientation.signs 13 0xa297a951a2615321a186a1656593529363929642a82132402140) = box26365_15_gram124_run0 :=
  box26365_15_gram124_run0_eq

private def box26365_15_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram124_run0 0 0 2 9 (-145075151852499) false).map Grid.toRows)
private def box26365_15_gram124_left : Option (Grid 12) := box26365_15_gram124_leftRows.map Grid.ofRows
private theorem box26365_15_gram124_left_eq : splitChild? row26365Orientation.signs box26365_15_gram124_run0 0 0 2 9 (-145075151852499) false = box26365_15_gram124_left := by decide +kernel

private def box26365_15_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram124_run0 0 0 2 9 (-145075151852499) true).map Grid.toRows)
private def box26365_15_gram124_right : Option (Grid 12) := box26365_15_gram124_rightRows.map Grid.ofRows
private theorem box26365_15_gram124_right_eq : splitChild? row26365Orientation.signs box26365_15_gram124_run0 0 0 2 9 (-145075151852499) true = box26365_15_gram124_right := by decide +kernel

private def box26365_15_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram124_left.bind (run row26365Orientation.signs 31 0xa165a1746174a75465935493a7427542549153915291a25121609340634091407140614071307320a186619421946094529376927492709296429042a821))).map Grid.toRows)
private def box26365_15_gram125_run0 : Option (Grid 12) := box26365_15_gram125_run0Rows.map Grid.ofRows
private theorem box26365_15_gram125_run0_eq : (box26365_15_gram124_left.bind (run row26365Orientation.signs 31 0xa165a1746174a75465935493a7427542549153915291a25121609340634091407140614071307320a186619421946094529376927492709296429042a821)) = box26365_15_gram125_run0 := by decide +kernel

private theorem box26365_15_gram125_run : box26365_15_gram124_left.bind (run row26365Orientation.signs 31 0xa165a1746174a75465935493a7427542549153915291a25121609340634091407140614071307320a186619421946094529376927492709296429042a821) = box26365_15_gram125_run0 :=
  box26365_15_gram125_run0_eq

def box26365_15_gram125 : Tree 12 := .close 31 0xa165a1746174a75465935493a7427542549153915291a25121609340634091407140614071307320a186619421946094529376927492709296429042a821
private theorem box26365_15_gram125_checked : box26365_15_gram125.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram124_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram125_run (by decide +kernel)

private def box26365_15_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram124_right.bind (run row26365Orientation.signs 6 0x219493645293639290729642))).map Grid.toRows)
private def box26365_15_gram126_run0 : Option (Grid 12) := box26365_15_gram126_run0Rows.map Grid.ofRows
private theorem box26365_15_gram126_run0_eq : (box26365_15_gram124_right.bind (run row26365Orientation.signs 6 0x219493645293639290729642)) = box26365_15_gram126_run0 := by decide +kernel

private theorem box26365_15_gram126_run : box26365_15_gram124_right.bind (run row26365Orientation.signs 6 0x219493645293639290729642) = box26365_15_gram126_run0 :=
  box26365_15_gram126_run0_eq

private def box26365_15_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram126_run0 0 0 2 4 (-111724276332200) false).map Grid.toRows)
private def box26365_15_gram126_left : Option (Grid 12) := box26365_15_gram126_leftRows.map Grid.ofRows
private theorem box26365_15_gram126_left_eq : splitChild? row26365Orientation.signs box26365_15_gram126_run0 0 0 2 4 (-111724276332200) false = box26365_15_gram126_left := by decide +kernel

private def box26365_15_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram126_run0 0 0 2 4 (-111724276332200) true).map Grid.toRows)
private def box26365_15_gram126_right : Option (Grid 12) := box26365_15_gram126_rightRows.map Grid.ofRows
private theorem box26365_15_gram126_right_eq : splitChild? row26365Orientation.signs box26365_15_gram126_run0 0 0 2 4 (-111724276332200) true = box26365_15_gram126_right := by decide +kernel

private def box26365_15_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram126_left.bind (run row26365Orientation.signs 30 0xa953a382a962a35253915291a861a361a2618261a251a821329021609340634091406140a1866194219460945293609296429042a821532132402140))).map Grid.toRows)
private def box26365_15_gram127_run0 : Option (Grid 12) := box26365_15_gram127_run0Rows.map Grid.ofRows
private theorem box26365_15_gram127_run0_eq : (box26365_15_gram126_left.bind (run row26365Orientation.signs 30 0xa953a382a962a35253915291a861a361a2618261a251a821329021609340634091406140a1866194219460945293609296429042a821532132402140)) = box26365_15_gram127_run0 := by decide +kernel

private theorem box26365_15_gram127_run : box26365_15_gram126_left.bind (run row26365Orientation.signs 30 0xa953a382a962a35253915291a861a361a2618261a251a821329021609340634091406140a1866194219460945293609296429042a821532132402140) = box26365_15_gram127_run0 :=
  box26365_15_gram127_run0_eq

def box26365_15_gram127 : Tree 12 := .close 30 0xa953a382a962a35253915291a861a361a2618261a251a821329021609340634091406140a1866194219460945293609296429042a821532132402140
private theorem box26365_15_gram127_checked : box26365_15_gram127.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram126_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram127_run (by decide +kernel)

private def box26365_15_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram126_right.bind (run row26365Orientation.signs 2 0x94209042))).map Grid.toRows)
private def box26365_15_gram128_run0 : Option (Grid 12) := box26365_15_gram128_run0Rows.map Grid.ofRows
private theorem box26365_15_gram128_run0_eq : (box26365_15_gram126_right.bind (run row26365Orientation.signs 2 0x94209042)) = box26365_15_gram128_run0 := by decide +kernel

private theorem box26365_15_gram128_run : box26365_15_gram126_right.bind (run row26365Orientation.signs 2 0x94209042) = box26365_15_gram128_run0 :=
  box26365_15_gram128_run0_eq

def box26365_15_gram128 : Tree 12 := .close 2 0x94209042
private theorem box26365_15_gram128_checked : box26365_15_gram128.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram126_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram128_run (by decide +kernel)

def box26365_15_gram126 : Tree 12 := .split 6 0x219493645293639290729642 2 4 (-111724276332200) box26365_15_gram127 box26365_15_gram128
private theorem box26365_15_gram126_checked : box26365_15_gram126.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram124_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram126_run box26365_15_gram126_left_eq box26365_15_gram126_right_eq box26365_15_gram127_checked box26365_15_gram128_checked

def box26365_15_gram124 : Tree 12 := .split 13 0xa297a951a2615321a186a1656593529363929642a82132402140 2 9 (-145075151852499) box26365_15_gram125 box26365_15_gram126
private theorem box26365_15_gram124_checked : box26365_15_gram124.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram123_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram124_run box26365_15_gram124_left_eq box26365_15_gram124_right_eq box26365_15_gram125_checked box26365_15_gram126_checked

private def box26365_15_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram123_right.bind (run row26365Orientation.signs 2 0x94209042))).map Grid.toRows)
private def box26365_15_gram129_run0 : Option (Grid 12) := box26365_15_gram129_run0Rows.map Grid.ofRows
private theorem box26365_15_gram129_run0_eq : (box26365_15_gram123_right.bind (run row26365Orientation.signs 2 0x94209042)) = box26365_15_gram129_run0 := by decide +kernel

private theorem box26365_15_gram129_run : box26365_15_gram123_right.bind (run row26365Orientation.signs 2 0x94209042) = box26365_15_gram129_run0 :=
  box26365_15_gram129_run0_eq

def box26365_15_gram129 : Tree 12 := .close 2 0x94209042
private theorem box26365_15_gram129_checked : box26365_15_gram129.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram123_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram129_run (by decide +kernel)

def box26365_15_gram123 : Tree 12 := .split 7 0x9140913090729041913070929072 2 4 (-109896036808968) box26365_15_gram124 box26365_15_gram129
private theorem box26365_15_gram123_checked : box26365_15_gram123.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram119_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram123_run box26365_15_gram123_left_eq box26365_15_gram123_right_eq box26365_15_gram124_checked box26365_15_gram129_checked

def box26365_15_gram119 : Tree 12 := .split 2 0x70427492 2 9 (-147884878191496) box26365_15_gram120 box26365_15_gram123
private theorem box26365_15_gram119_checked : box26365_15_gram119.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram101_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram119_run box26365_15_gram119_left_eq box26365_15_gram119_right_eq box26365_15_gram120_checked box26365_15_gram123_checked

def box26365_15_gram101 : Tree 12 := .split 1 0xa165 2 4 (-113552515855432) box26365_15_gram102 box26365_15_gram119
theorem box26365_15_gram101_checked : box26365_15_gram101.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram77_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram101_run box26365_15_gram101_left_eq box26365_15_gram101_right_eq box26365_15_gram102_checked box26365_15_gram119_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
