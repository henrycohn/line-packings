module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box07.Bounds

/-! # Gram checks for row 27679 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27679_7_gram56_run : box27679_7_gram50_right.bind (run row27679Orientation.signs 0 0x0) = box27679_7_gram50_right :=
  run_from_zero row27679Orientation.signs 0 box27679_7_gram50_right

private def box27679_7_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram50_right 0 0 3 4 (156515704521614) false).map Grid.toRows)
private def box27679_7_gram56_left : Option (Grid 12) := box27679_7_gram56_leftRows.map Grid.ofRows
private theorem box27679_7_gram56_left_eq : splitChild? row27679Orientation.signs box27679_7_gram50_right 0 0 3 4 (156515704521614) false = box27679_7_gram56_left := by decide +kernel

private def box27679_7_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram50_right 0 0 3 4 (156515704521614) true).map Grid.toRows)
private def box27679_7_gram56_right : Option (Grid 12) := box27679_7_gram56_rightRows.map Grid.ofRows
private theorem box27679_7_gram56_right_eq : splitChild? row27679Orientation.signs box27679_7_gram50_right 0 0 3 4 (156515704521614) true = box27679_7_gram56_right := by decide +kernel

private def box27679_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram56_left.bind (run row27679Orientation.signs 5 0x90438043754154314031))).map Grid.toRows)
private def box27679_7_gram57_run0 : Option (Grid 12) := box27679_7_gram57_run0Rows.map Grid.ofRows
private theorem box27679_7_gram57_run0_eq : (box27679_7_gram56_left.bind (run row27679Orientation.signs 5 0x90438043754154314031)) = box27679_7_gram57_run0 := by decide +kernel

private theorem box27679_7_gram57_run : box27679_7_gram56_left.bind (run row27679Orientation.signs 5 0x90438043754154314031) = box27679_7_gram57_run0 :=
  box27679_7_gram57_run0_eq

private def box27679_7_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram57_run0 0 0 1 7 (-109803539974405) false).map Grid.toRows)
private def box27679_7_gram57_left : Option (Grid 12) := box27679_7_gram57_leftRows.map Grid.ofRows
private theorem box27679_7_gram57_left_eq : splitChild? row27679Orientation.signs box27679_7_gram57_run0 0 0 1 7 (-109803539974405) false = box27679_7_gram57_left := by decide +kernel

private def box27679_7_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram57_run0 0 0 1 7 (-109803539974405) true).map Grid.toRows)
private def box27679_7_gram57_right : Option (Grid 12) := box27679_7_gram57_rightRows.map Grid.ofRows
private theorem box27679_7_gram57_right_eq : splitChild? row27679Orientation.signs box27679_7_gram57_run0 0 0 1 7 (-109803539974405) true = box27679_7_gram57_right := by decide +kernel

private def box27679_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram57_left.bind (run row27679Orientation.signs 26 0x75bab540504154717541b084b490b08475a3b49075baa387a897a397b084b793327098409740b08380737653b543547173417041))).map Grid.toRows)
private def box27679_7_gram58_run0 : Option (Grid 12) := box27679_7_gram58_run0Rows.map Grid.ofRows
private theorem box27679_7_gram58_run0_eq : (box27679_7_gram57_left.bind (run row27679Orientation.signs 26 0x75bab540504154717541b084b490b08475a3b49075baa387a897a397b084b793327098409740b08380737653b543547173417041)) = box27679_7_gram58_run0 := by decide +kernel

private theorem box27679_7_gram58_run : box27679_7_gram57_left.bind (run row27679Orientation.signs 26 0x75bab540504154717541b084b490b08475a3b49075baa387a897a397b084b793327098409740b08380737653b543547173417041) = box27679_7_gram58_run0 :=
  box27679_7_gram58_run0_eq

private def box27679_7_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram58_run0 0 0 3 4 (151492937934378) false).map Grid.toRows)
private def box27679_7_gram58_left : Option (Grid 12) := box27679_7_gram58_leftRows.map Grid.ofRows
private theorem box27679_7_gram58_left_eq : splitChild? row27679Orientation.signs box27679_7_gram58_run0 0 0 3 4 (151492937934378) false = box27679_7_gram58_left := by decide +kernel

private def box27679_7_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram58_run0 0 0 3 4 (151492937934378) true).map Grid.toRows)
private def box27679_7_gram58_right : Option (Grid 12) := box27679_7_gram58_rightRows.map Grid.ofRows
private theorem box27679_7_gram58_right_eq : splitChild? row27679Orientation.signs box27679_7_gram58_run0 0 0 3 4 (151492937934378) true = box27679_7_gram58_right := by decide +kernel

private def box27679_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram58_left.bind (run row27679Orientation.signs 32 0xb0a4b054a054a073a453a4715471b49075bab5a7a387a187a087b7a5a175b584b084a174a854a35475a38173a453a4715471a321b790b49032709740854084308130213075ba85a7a387a175b084a174b7938073a453b543904380433271754173415341704154314031))).map Grid.toRows)
private def box27679_7_gram59_run0 : Option (Grid 12) := box27679_7_gram59_run0Rows.map Grid.ofRows
private theorem box27679_7_gram59_run0_eq : (box27679_7_gram58_left.bind (run row27679Orientation.signs 32 0xb0a4b054a054a073a453a4715471b49075bab5a7a387a187a087b7a5a175b584b084a174a854a35475a38173a453a4715471a321b790b49032709740854084308130213075ba85a7a387a175b084a174b7938073a453b543904380433271754173415341704154314031)) = box27679_7_gram59_run0 := by decide +kernel

private def box27679_7_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram59_run0.bind (run row27679Orientation.signs 21 0xb0a4b054a054a073a453a4715471b49075bab5a7a387a187a087b7a5a175b584b084a174a854a35475a3))).map Grid.toRows)
private def box27679_7_gram59_run32 : Option (Grid 12) := box27679_7_gram59_run32Rows.map Grid.ofRows
private theorem box27679_7_gram59_run32_eq : (box27679_7_gram59_run0.bind (run row27679Orientation.signs 21 0xb0a4b054a054a073a453a4715471b49075bab5a7a387a187a087b7a5a175b584b084a174a854a35475a3)) = box27679_7_gram59_run32 := by decide +kernel

private theorem box27679_7_gram59_run : box27679_7_gram58_left.bind (run row27679Orientation.signs 53 0xb0a4b054a054a073a453a4715471b49075bab5a7a387a187a087b7a5a175b584b084a174a854a35475a38173a453a4715471a321b790b49032709740854084308130213075ba85a7a387a175b084a174b7938073a453b543904380433271754173415341704154314031) = box27679_7_gram59_run32 :=
  run_from_eq row27679Orientation.signs 32 21 0xb0a4b054a054a073a453a4715471b49075bab5a7a387a187a087b7a5a175b584b084a174a854a35475a38173a453a4715471a321b790b49032709740854084308130213075ba85a7a387a175b084a174b7938073a453b543904380433271754173415341704154314031 box27679_7_gram59_run0_eq (box27679_7_gram59_run32_eq)

def box27679_7_gram59 : Tree 12 := .close 53 0xb0a4b054a054a073a453a4715471b49075bab5a7a387a187a087b7a5a175b584b084a174a854a35475a38173a453a4715471a321b790b49032709740854084308130213075ba85a7a387a175b084a174b7938073a453b543904380433271754173415341704154314031
private theorem box27679_7_gram59_checked : box27679_7_gram59.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram58_left = true :=
  Tree.checkToFrom_close_eq box27679_7_gram59_run (by decide +kernel)

private def box27679_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram58_right.bind (run row27679Orientation.signs 32 0x327532655273735253717541543175bab5a763975296b7a5527376329571537175415431b790b54075bab084547153415041b790b490927032709740b540843075bab084b7938073b5439143904380435471327173415341704140318430))).map Grid.toRows)
private def box27679_7_gram60_run0 : Option (Grid 12) := box27679_7_gram60_run0Rows.map Grid.ofRows
private theorem box27679_7_gram60_run0_eq : (box27679_7_gram58_right.bind (run row27679Orientation.signs 32 0x327532655273735253717541543175bab5a763975296b7a5527376329571537175415431b790b54075bab084547153415041b790b490927032709740b540843075bab084b7938073b5439143904380435471327173415341704140318430)) = box27679_7_gram60_run0 := by decide +kernel

private def box27679_7_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram60_run0.bind (run row27679Orientation.signs 15 0x327532655273735253717541543175bab5a763975296b7a5527376329571))).map Grid.toRows)
private def box27679_7_gram60_run32 : Option (Grid 12) := box27679_7_gram60_run32Rows.map Grid.ofRows
private theorem box27679_7_gram60_run32_eq : (box27679_7_gram60_run0.bind (run row27679Orientation.signs 15 0x327532655273735253717541543175bab5a763975296b7a5527376329571)) = box27679_7_gram60_run32 := by decide +kernel

private theorem box27679_7_gram60_run : box27679_7_gram58_right.bind (run row27679Orientation.signs 47 0x327532655273735253717541543175bab5a763975296b7a5527376329571537175415431b790b54075bab084547153415041b790b490927032709740b540843075bab084b7938073b5439143904380435471327173415341704140318430) = box27679_7_gram60_run32 :=
  run_from_eq row27679Orientation.signs 32 15 0x327532655273735253717541543175bab5a763975296b7a5527376329571537175415431b790b54075bab084547153415041b790b490927032709740b540843075bab084b7938073b5439143904380435471327173415341704140318430 box27679_7_gram60_run0_eq (box27679_7_gram60_run32_eq)

def box27679_7_gram60 : Tree 12 := .close 47 0x327532655273735253717541543175bab5a763975296b7a5527376329571537175415431b790b54075bab084547153415041b790b490927032709740b540843075bab084b7938073b5439143904380435471327173415341704140318430
private theorem box27679_7_gram60_checked : box27679_7_gram60.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram58_right = true :=
  Tree.checkToFrom_close_eq box27679_7_gram60_run (by decide +kernel)

def box27679_7_gram58 : Tree 12 := .split 26 0x75bab540504154717541b084b490b08475a3b49075baa387a897a397b084b793327098409740b08380737653b543547173417041 3 4 (151492937934378) box27679_7_gram59 box27679_7_gram60
private theorem box27679_7_gram58_checked : box27679_7_gram58.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram57_left = true :=
  Tree.checkToFrom_split_eq box27679_7_gram58_run box27679_7_gram58_left_eq box27679_7_gram58_right_eq box27679_7_gram59_checked box27679_7_gram60_checked

private def box27679_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram57_right.bind (run row27679Orientation.signs 7 0xa897327098409740807373417041))).map Grid.toRows)
private def box27679_7_gram61_run0 : Option (Grid 12) := box27679_7_gram61_run0Rows.map Grid.ofRows
private theorem box27679_7_gram61_run0_eq : (box27679_7_gram57_right.bind (run row27679Orientation.signs 7 0xa897327098409740807373417041)) = box27679_7_gram61_run0 := by decide +kernel

private theorem box27679_7_gram61_run : box27679_7_gram57_right.bind (run row27679Orientation.signs 7 0xa897327098409740807373417041) = box27679_7_gram61_run0 :=
  box27679_7_gram61_run0_eq

private def box27679_7_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram61_run0 0 0 3 4 (151492937934378) false).map Grid.toRows)
private def box27679_7_gram61_left : Option (Grid 12) := box27679_7_gram61_leftRows.map Grid.ofRows
private theorem box27679_7_gram61_left_eq : splitChild? row27679Orientation.signs box27679_7_gram61_run0 0 0 3 4 (151492937934378) false = box27679_7_gram61_left := by decide +kernel

private def box27679_7_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram61_run0 0 0 3 4 (151492937934378) true).map Grid.toRows)
private def box27679_7_gram61_right : Option (Grid 12) := box27679_7_gram61_rightRows.map Grid.ofRows
private theorem box27679_7_gram61_right_eq : splitChild? row27679Orientation.signs box27679_7_gram61_run0 0 0 3 4 (151492937934378) true = box27679_7_gram61_right := by decide +kernel

private def box27679_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram61_left.bind (run row27679Orientation.signs 32 0xa174a493a952a352a1525341a9b052baa097a387a287b2965296a1759265b684b584b084b054857352736453b281a871957154715371a0518621a9b0b49075ba86b985a7a187a0875296a895a095a175b08475a3b193b54350439571857184715471a9b0b790b4909270b39885a7a897a397a097a387a087b08475a384938193a9739873827321739741a821b490b29092703270984097408430a397a387b083827381736173217380739843b6439143904380433271754173417041643154314031))).map Grid.toRows)
private def box27679_7_gram62_run0 : Option (Grid 12) := box27679_7_gram62_run0Rows.map Grid.ofRows
private theorem box27679_7_gram62_run0_eq : (box27679_7_gram61_left.bind (run row27679Orientation.signs 32 0xa174a493a952a352a1525341a9b052baa097a387a287b2965296a1759265b684b584b084b054857352736453b281a871957154715371a0518621a9b0b49075ba86b985a7a187a0875296a895a095a175b08475a3b193b54350439571857184715471a9b0b790b4909270b39885a7a897a397a097a387a087b08475a384938193a9739873827321739741a821b490b29092703270984097408430a397a387b083827381736173217380739843b6439143904380433271754173417041643154314031)) = box27679_7_gram62_run0 := by decide +kernel

private def box27679_7_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram62_run0.bind (run row27679Orientation.signs 32 0xa174a493a952a352a1525341a9b052baa097a387a287b2965296a1759265b684b584b084b054857352736453b281a871957154715371a0518621a9b0b49075ba86b985a7a187a0875296a895a095a175b08475a3b193b54350439571857184715471a9b0b790b4909270b39885a7a897a397a097a387a087b08475a384938193a973))).map Grid.toRows)
private def box27679_7_gram62_run32 : Option (Grid 12) := box27679_7_gram62_run32Rows.map Grid.ofRows
private theorem box27679_7_gram62_run32_eq : (box27679_7_gram62_run0.bind (run row27679Orientation.signs 32 0xa174a493a952a352a1525341a9b052baa097a387a287b2965296a1759265b684b584b084b054857352736453b281a871957154715371a0518621a9b0b49075ba86b985a7a187a0875296a895a095a175b08475a3b193b54350439571857184715471a9b0b790b4909270b39885a7a897a397a097a387a087b08475a384938193a973)) = box27679_7_gram62_run32 := by decide +kernel

private def box27679_7_gram62_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram62_run32.bind (run row27679Orientation.signs 32 0xa174a493a952a352a1525341a9b052baa097a387a287b2965296a1759265b684b584b084b054857352736453b281a871957154715371a0518621a9b0b49075ba86b9))).map Grid.toRows)
private def box27679_7_gram62_run64 : Option (Grid 12) := box27679_7_gram62_run64Rows.map Grid.ofRows
private theorem box27679_7_gram62_run64_eq : (box27679_7_gram62_run32.bind (run row27679Orientation.signs 32 0xa174a493a952a352a1525341a9b052baa097a387a287b2965296a1759265b684b584b084b054857352736453b281a871957154715371a0518621a9b0b49075ba86b9)) = box27679_7_gram62_run64 := by decide +kernel

private def box27679_7_gram62_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram62_run64.bind (run row27679Orientation.signs 1 0xa174))).map Grid.toRows)
private def box27679_7_gram62_run96 : Option (Grid 12) := box27679_7_gram62_run96Rows.map Grid.ofRows
private theorem box27679_7_gram62_run96_eq : (box27679_7_gram62_run64.bind (run row27679Orientation.signs 1 0xa174)) = box27679_7_gram62_run96 := by decide +kernel

private theorem box27679_7_gram62_run : box27679_7_gram61_left.bind (run row27679Orientation.signs 97 0xa174a493a952a352a1525341a9b052baa097a387a287b2965296a1759265b684b584b084b054857352736453b281a871957154715371a0518621a9b0b49075ba86b985a7a187a0875296a895a095a175b08475a3b193b54350439571857184715471a9b0b790b4909270b39885a7a897a397a097a387a087b08475a384938193a9739873827321739741a821b490b29092703270984097408430a397a387b083827381736173217380739843b6439143904380433271754173417041643154314031) = box27679_7_gram62_run96 :=
  run_from_eq row27679Orientation.signs 32 65 0xa174a493a952a352a1525341a9b052baa097a387a287b2965296a1759265b684b584b084b054857352736453b281a871957154715371a0518621a9b0b49075ba86b985a7a187a0875296a895a095a175b08475a3b193b54350439571857184715471a9b0b790b4909270b39885a7a897a397a097a387a087b08475a384938193a9739873827321739741a821b490b29092703270984097408430a397a387b083827381736173217380739843b6439143904380433271754173417041643154314031 box27679_7_gram62_run0_eq (run_from_eq row27679Orientation.signs 32 33 0xa174a493a952a352a1525341a9b052baa097a387a287b2965296a1759265b684b584b084b054857352736453b281a871957154715371a0518621a9b0b49075ba86b985a7a187a0875296a895a095a175b08475a3b193b54350439571857184715471a9b0b790b4909270b39885a7a897a397a097a387a087b08475a384938193a973 box27679_7_gram62_run32_eq (run_from_eq row27679Orientation.signs 32 1 0xa174a493a952a352a1525341a9b052baa097a387a287b2965296a1759265b684b584b084b054857352736453b281a871957154715371a0518621a9b0b49075ba86b9 box27679_7_gram62_run64_eq (box27679_7_gram62_run96_eq)))

def box27679_7_gram62 : Tree 12 := .close 97 0xa174a493a952a352a1525341a9b052baa097a387a287b2965296a1759265b684b584b084b054857352736453b281a871957154715371a0518621a9b0b49075ba86b985a7a187a0875296a895a095a175b08475a3b193b54350439571857184715471a9b0b790b4909270b39885a7a897a397a097a387a087b08475a384938193a9739873827321739741a821b490b29092703270984097408430a397a387b083827381736173217380739843b6439143904380433271754173417041643154314031
private theorem box27679_7_gram62_checked : box27679_7_gram62.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram61_left = true :=
  Tree.checkToFrom_close_eq box27679_7_gram62_run (by decide +kernel)

private def box27679_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram61_right.bind (run row27679Orientation.signs 32 0x327676a5a695a6753275a96576a375a3a673a352763275329571a3715371a341a9b0a49075ba6397a097a387a1875296a895a695a095a175b084a17452737632753295718521a9b0a4b0b490b54075ba85a7639775965296a895a09585b4b08475a35273a073b5435043763295715471a9b0b790b490927085a7a897a3976397a097b08475a3a97382732173763297418531b4903270984097408430a397a387a087b384b0848193b083817380739843914390438043734170414031))).map Grid.toRows)
private def box27679_7_gram63_run0 : Option (Grid 12) := box27679_7_gram63_run0Rows.map Grid.ofRows
private theorem box27679_7_gram63_run0_eq : (box27679_7_gram61_right.bind (run row27679Orientation.signs 32 0x327676a5a695a6753275a96576a375a3a673a352763275329571a3715371a341a9b0a49075ba6397a097a387a1875296a895a695a095a175b084a17452737632753295718521a9b0a4b0b490b54075ba85a7639775965296a895a09585b4b08475a35273a073b5435043763295715471a9b0b790b490927085a7a897a3976397a097b08475a3a97382732173763297418531b4903270984097408430a397a387a087b384b0848193b083817380739843914390438043734170414031)) = box27679_7_gram63_run0 := by decide +kernel

private def box27679_7_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram63_run0.bind (run row27679Orientation.signs 32 0x327676a5a695a6753275a96576a375a3a673a352763275329571a3715371a341a9b0a49075ba6397a097a387a1875296a895a695a095a175b084a17452737632753295718521a9b0a4b0b490b54075ba85a7639775965296a895a09585b4b08475a35273a073b5435043763295715471a9b0b790b490927085a7a897))).map Grid.toRows)
private def box27679_7_gram63_run32 : Option (Grid 12) := box27679_7_gram63_run32Rows.map Grid.ofRows
private theorem box27679_7_gram63_run32_eq : (box27679_7_gram63_run0.bind (run row27679Orientation.signs 32 0x327676a5a695a6753275a96576a375a3a673a352763275329571a3715371a341a9b0a49075ba6397a097a387a1875296a895a695a095a175b084a17452737632753295718521a9b0a4b0b490b54075ba85a7639775965296a895a09585b4b08475a35273a073b5435043763295715471a9b0b790b490927085a7a897)) = box27679_7_gram63_run32 := by decide +kernel

private def box27679_7_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram63_run32.bind (run row27679Orientation.signs 30 0x327676a5a695a6753275a96576a375a3a673a352763275329571a3715371a341a9b0a49075ba6397a097a387a1875296a895a695a095a175b084a174))).map Grid.toRows)
private def box27679_7_gram63_run64 : Option (Grid 12) := box27679_7_gram63_run64Rows.map Grid.ofRows
private theorem box27679_7_gram63_run64_eq : (box27679_7_gram63_run32.bind (run row27679Orientation.signs 30 0x327676a5a695a6753275a96576a375a3a673a352763275329571a3715371a341a9b0a49075ba6397a097a387a1875296a895a695a095a175b084a174)) = box27679_7_gram63_run64 := by decide +kernel

private theorem box27679_7_gram63_run : box27679_7_gram61_right.bind (run row27679Orientation.signs 94 0x327676a5a695a6753275a96576a375a3a673a352763275329571a3715371a341a9b0a49075ba6397a097a387a1875296a895a695a095a175b084a17452737632753295718521a9b0a4b0b490b54075ba85a7639775965296a895a09585b4b08475a35273a073b5435043763295715471a9b0b790b490927085a7a897a3976397a097b08475a3a97382732173763297418531b4903270984097408430a397a387a087b384b0848193b083817380739843914390438043734170414031) = box27679_7_gram63_run64 :=
  run_from_eq row27679Orientation.signs 32 62 0x327676a5a695a6753275a96576a375a3a673a352763275329571a3715371a341a9b0a49075ba6397a097a387a1875296a895a695a095a175b084a17452737632753295718521a9b0a4b0b490b54075ba85a7639775965296a895a09585b4b08475a35273a073b5435043763295715471a9b0b790b490927085a7a897a3976397a097b08475a3a97382732173763297418531b4903270984097408430a397a387a087b384b0848193b083817380739843914390438043734170414031 box27679_7_gram63_run0_eq (run_from_eq row27679Orientation.signs 32 30 0x327676a5a695a6753275a96576a375a3a673a352763275329571a3715371a341a9b0a49075ba6397a097a387a1875296a895a695a095a175b084a17452737632753295718521a9b0a4b0b490b54075ba85a7639775965296a895a09585b4b08475a35273a073b5435043763295715471a9b0b790b490927085a7a897 box27679_7_gram63_run32_eq (box27679_7_gram63_run64_eq))

def box27679_7_gram63 : Tree 12 := .close 94 0x327676a5a695a6753275a96576a375a3a673a352763275329571a3715371a341a9b0a49075ba6397a097a387a1875296a895a695a095a175b084a17452737632753295718521a9b0a4b0b490b54075ba85a7639775965296a895a09585b4b08475a35273a073b5435043763295715471a9b0b790b490927085a7a897a3976397a097b08475a3a97382732173763297418531b4903270984097408430a397a387a087b384b0848193b083817380739843914390438043734170414031
private theorem box27679_7_gram63_checked : box27679_7_gram63.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram61_right = true :=
  Tree.checkToFrom_close_eq box27679_7_gram63_run (by decide +kernel)

def box27679_7_gram61 : Tree 12 := .split 7 0xa897327098409740807373417041 3 4 (151492937934378) box27679_7_gram62 box27679_7_gram63
private theorem box27679_7_gram61_checked : box27679_7_gram61.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram57_right = true :=
  Tree.checkToFrom_split_eq box27679_7_gram61_run box27679_7_gram61_left_eq box27679_7_gram61_right_eq box27679_7_gram62_checked box27679_7_gram63_checked

def box27679_7_gram57 : Tree 12 := .split 5 0x90438043754154314031 1 7 (-109803539974405) box27679_7_gram58 box27679_7_gram61
private theorem box27679_7_gram57_checked : box27679_7_gram57.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram56_left = true :=
  Tree.checkToFrom_split_eq box27679_7_gram57_run box27679_7_gram57_left_eq box27679_7_gram57_right_eq box27679_7_gram58_checked box27679_7_gram61_checked

private def box27679_7_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram56_right.bind (run row27679Orientation.signs 6 0xb083b3849043804354314031))).map Grid.toRows)
private def box27679_7_gram64_run0 : Option (Grid 12) := box27679_7_gram64_run0Rows.map Grid.ofRows
private theorem box27679_7_gram64_run0_eq : (box27679_7_gram56_right.bind (run row27679Orientation.signs 6 0xb083b3849043804354314031)) = box27679_7_gram64_run0 := by decide +kernel

private theorem box27679_7_gram64_run : box27679_7_gram56_right.bind (run row27679Orientation.signs 6 0xb083b3849043804354314031) = box27679_7_gram64_run0 :=
  box27679_7_gram64_run0_eq

private def box27679_7_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram64_run0 0 0 1 7 (-109803539974405) false).map Grid.toRows)
private def box27679_7_gram64_left : Option (Grid 12) := box27679_7_gram64_leftRows.map Grid.ofRows
private theorem box27679_7_gram64_left_eq : splitChild? row27679Orientation.signs box27679_7_gram64_run0 0 0 1 7 (-109803539974405) false = box27679_7_gram64_left := by decide +kernel

private def box27679_7_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram64_run0 0 0 1 7 (-109803539974405) true).map Grid.toRows)
private def box27679_7_gram64_right : Option (Grid 12) := box27679_7_gram64_rightRows.map Grid.ofRows
private theorem box27679_7_gram64_right_eq : splitChild? row27679Orientation.signs box27679_7_gram64_run0 0 0 1 7 (-109803539974405) true = box27679_7_gram64_right := by decide +kernel

private def box27679_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram64_left.bind (run row27679Orientation.signs 13 0x547175bab543547175bab5435471b790b4909740b08470417531))).map Grid.toRows)
private def box27679_7_gram65_run0 : Option (Grid 12) := box27679_7_gram65_run0Rows.map Grid.ofRows
private theorem box27679_7_gram65_run0_eq : (box27679_7_gram64_left.bind (run row27679Orientation.signs 13 0x547175bab543547175bab5435471b790b4909740b08470417531)) = box27679_7_gram65_run0 := by decide +kernel

private theorem box27679_7_gram65_run : box27679_7_gram64_left.bind (run row27679Orientation.signs 13 0x547175bab543547175bab5435471b790b4909740b08470417531) = box27679_7_gram65_run0 :=
  box27679_7_gram65_run0_eq

private def box27679_7_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram65_run0 0 0 3 4 (161538471108850) false).map Grid.toRows)
private def box27679_7_gram65_left : Option (Grid 12) := box27679_7_gram65_leftRows.map Grid.ofRows
private theorem box27679_7_gram65_left_eq : splitChild? row27679Orientation.signs box27679_7_gram65_run0 0 0 3 4 (161538471108850) false = box27679_7_gram65_left := by decide +kernel

private def box27679_7_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram65_run0 0 0 3 4 (161538471108850) true).map Grid.toRows)
private def box27679_7_gram65_right : Option (Grid 12) := box27679_7_gram65_rightRows.map Grid.ofRows
private theorem box27679_7_gram65_right_eq : splitChild? row27679Orientation.signs box27679_7_gram65_run0 0 0 3 4 (161538471108850) true = box27679_7_gram65_right := by decide +kernel

private def box27679_7_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram65_left.bind (run row27679Orientation.signs 32 0xb1a7b197b7a5b584a1527532547154318521b790b490219075bab5a785a7329775965296b7a59265b084a854b054a4735273763275329571a47154715371b490b54075bab5a785a7a8976397a3875296a975a175b584b084527376535043763275329571857154715371b790b49075ba63975296b0845273b5437632957154718271983175315431b790b49092703270974075bab084b1938193b78384739843b543914390438043327173415341704154314031))).map Grid.toRows)
private def box27679_7_gram66_run0 : Option (Grid 12) := box27679_7_gram66_run0Rows.map Grid.ofRows
private theorem box27679_7_gram66_run0_eq : (box27679_7_gram65_left.bind (run row27679Orientation.signs 32 0xb1a7b197b7a5b584a1527532547154318521b790b490219075bab5a785a7329775965296b7a59265b084a854b054a4735273763275329571a47154715371b490b54075bab5a785a7a8976397a3875296a975a175b584b084527376535043763275329571857154715371b790b49075ba63975296b0845273b5437632957154718271983175315431b790b49092703270974075bab084b1938193b78384739843b543914390438043327173415341704154314031)) = box27679_7_gram66_run0 := by decide +kernel

private def box27679_7_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram66_run0.bind (run row27679Orientation.signs 32 0xb1a7b197b7a5b584a1527532547154318521b790b490219075bab5a785a7329775965296b7a59265b084a854b054a4735273763275329571a47154715371b490b54075bab5a785a7a8976397a3875296a975a175b584b084527376535043763275329571857154715371b790b49075ba63975296))).map Grid.toRows)
private def box27679_7_gram66_run32 : Option (Grid 12) := box27679_7_gram66_run32Rows.map Grid.ofRows
private theorem box27679_7_gram66_run32_eq : (box27679_7_gram66_run0.bind (run row27679Orientation.signs 32 0xb1a7b197b7a5b584a1527532547154318521b790b490219075bab5a785a7329775965296b7a59265b084a854b054a4735273763275329571a47154715371b490b54075bab5a785a7a8976397a3875296a975a175b584b084527376535043763275329571857154715371b790b49075ba63975296)) = box27679_7_gram66_run32 := by decide +kernel

private def box27679_7_gram66_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram66_run32.bind (run row27679Orientation.signs 26 0xb1a7b197b7a5b584a1527532547154318521b790b490219075bab5a785a7329775965296b7a59265b084a854b054a47352737632))).map Grid.toRows)
private def box27679_7_gram66_run64 : Option (Grid 12) := box27679_7_gram66_run64Rows.map Grid.ofRows
private theorem box27679_7_gram66_run64_eq : (box27679_7_gram66_run32.bind (run row27679Orientation.signs 26 0xb1a7b197b7a5b584a1527532547154318521b790b490219075bab5a785a7329775965296b7a59265b084a854b054a47352737632)) = box27679_7_gram66_run64 := by decide +kernel

private theorem box27679_7_gram66_run : box27679_7_gram65_left.bind (run row27679Orientation.signs 90 0xb1a7b197b7a5b584a1527532547154318521b790b490219075bab5a785a7329775965296b7a59265b084a854b054a4735273763275329571a47154715371b490b54075bab5a785a7a8976397a3875296a975a175b584b084527376535043763275329571857154715371b790b49075ba63975296b0845273b5437632957154718271983175315431b790b49092703270974075bab084b1938193b78384739843b543914390438043327173415341704154314031) = box27679_7_gram66_run64 :=
  run_from_eq row27679Orientation.signs 32 58 0xb1a7b197b7a5b584a1527532547154318521b790b490219075bab5a785a7329775965296b7a59265b084a854b054a4735273763275329571a47154715371b490b54075bab5a785a7a8976397a3875296a975a175b584b084527376535043763275329571857154715371b790b49075ba63975296b0845273b5437632957154718271983175315431b790b49092703270974075bab084b1938193b78384739843b543914390438043327173415341704154314031 box27679_7_gram66_run0_eq (run_from_eq row27679Orientation.signs 32 26 0xb1a7b197b7a5b584a1527532547154318521b790b490219075bab5a785a7329775965296b7a59265b084a854b054a4735273763275329571a47154715371b490b54075bab5a785a7a8976397a3875296a975a175b584b084527376535043763275329571857154715371b790b49075ba63975296 box27679_7_gram66_run32_eq (box27679_7_gram66_run64_eq))

def box27679_7_gram66 : Tree 12 := .close 90 0xb1a7b197b7a5b584a1527532547154318521b790b490219075bab5a785a7329775965296b7a59265b084a854b054a4735273763275329571a47154715371b490b54075bab5a785a7a8976397a3875296a975a175b584b084527376535043763275329571857154715371b790b49075ba63975296b0845273b5437632957154718271983175315431b790b49092703270974075bab084b1938193b78384739843b543914390438043327173415341704154314031
private theorem box27679_7_gram66_checked : box27679_7_gram66.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram65_left = true :=
  Tree.checkToFrom_close_eq box27679_7_gram66_run (by decide +kernel)

private def box27679_7_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram65_right.bind (run row27679Orientation.signs 28 0x735275ba5296b5845273957185715471b790b49075bab084b790b490927032709740b084819384739843b543914390438043734170414031))).map Grid.toRows)
private def box27679_7_gram67_run0 : Option (Grid 12) := box27679_7_gram67_run0Rows.map Grid.ofRows
private theorem box27679_7_gram67_run0_eq : (box27679_7_gram65_right.bind (run row27679Orientation.signs 28 0x735275ba5296b5845273957185715471b790b49075bab084b790b490927032709740b084819384739843b543914390438043734170414031)) = box27679_7_gram67_run0 := by decide +kernel

private theorem box27679_7_gram67_run : box27679_7_gram65_right.bind (run row27679Orientation.signs 28 0x735275ba5296b5845273957185715471b790b49075bab084b790b490927032709740b084819384739843b543914390438043734170414031) = box27679_7_gram67_run0 :=
  box27679_7_gram67_run0_eq

def box27679_7_gram67 : Tree 12 := .close 28 0x735275ba5296b5845273957185715471b790b49075bab084b790b490927032709740b084819384739843b543914390438043734170414031
private theorem box27679_7_gram67_checked : box27679_7_gram67.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram65_right = true :=
  Tree.checkToFrom_close_eq box27679_7_gram67_run (by decide +kernel)

def box27679_7_gram65 : Tree 12 := .split 13 0x547175bab543547175bab5435471b790b4909740b08470417531 3 4 (161538471108850) box27679_7_gram66 box27679_7_gram67
private theorem box27679_7_gram65_checked : box27679_7_gram65.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram64_left = true :=
  Tree.checkToFrom_split_eq box27679_7_gram65_run box27679_7_gram65_left_eq box27679_7_gram65_right_eq box27679_7_gram66_checked box27679_7_gram67_checked

private def box27679_7_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram64_right.bind (run row27679Orientation.signs 1 0xb490))).map Grid.toRows)
private def box27679_7_gram68_run0 : Option (Grid 12) := box27679_7_gram68_run0Rows.map Grid.ofRows
private theorem box27679_7_gram68_run0_eq : (box27679_7_gram64_right.bind (run row27679Orientation.signs 1 0xb490)) = box27679_7_gram68_run0 := by decide +kernel

private theorem box27679_7_gram68_run : box27679_7_gram64_right.bind (run row27679Orientation.signs 1 0xb490) = box27679_7_gram68_run0 :=
  box27679_7_gram68_run0_eq

private def box27679_7_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram68_run0 0 0 3 4 (161538471108850) false).map Grid.toRows)
private def box27679_7_gram68_left : Option (Grid 12) := box27679_7_gram68_leftRows.map Grid.ofRows
private theorem box27679_7_gram68_left_eq : splitChild? row27679Orientation.signs box27679_7_gram68_run0 0 0 3 4 (161538471108850) false = box27679_7_gram68_left := by decide +kernel

private def box27679_7_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram68_run0 0 0 3 4 (161538471108850) true).map Grid.toRows)
private def box27679_7_gram68_right : Option (Grid 12) := box27679_7_gram68_rightRows.map Grid.ofRows
private theorem box27679_7_gram68_right_eq : splitChild? row27679Orientation.signs box27679_7_gram68_run0 0 0 3 4 (161538471108850) true = box27679_7_gram68_right := by decide +kernel

private def box27679_7_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram68_left.bind (run row27679Orientation.signs 32 0x71baa1b8b1a781a7a152a8215296a17552737532957175ba75965296b543763295715471927075ba82732173b79032709740b084b1938073b54391439043804354717341704154314031))).map Grid.toRows)
private def box27679_7_gram69_run0 : Option (Grid 12) := box27679_7_gram69_run0Rows.map Grid.ofRows
private theorem box27679_7_gram69_run0_eq : (box27679_7_gram68_left.bind (run row27679Orientation.signs 32 0x71baa1b8b1a781a7a152a8215296a17552737532957175ba75965296b543763295715471927075ba82732173b79032709740b084b1938073b54391439043804354717341704154314031)) = box27679_7_gram69_run0 := by decide +kernel

private def box27679_7_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram69_run0.bind (run row27679Orientation.signs 5 0x71baa1b8b1a781a7a152))).map Grid.toRows)
private def box27679_7_gram69_run32 : Option (Grid 12) := box27679_7_gram69_run32Rows.map Grid.ofRows
private theorem box27679_7_gram69_run32_eq : (box27679_7_gram69_run0.bind (run row27679Orientation.signs 5 0x71baa1b8b1a781a7a152)) = box27679_7_gram69_run32 := by decide +kernel

private theorem box27679_7_gram69_run : box27679_7_gram68_left.bind (run row27679Orientation.signs 37 0x71baa1b8b1a781a7a152a8215296a17552737532957175ba75965296b543763295715471927075ba82732173b79032709740b084b1938073b54391439043804354717341704154314031) = box27679_7_gram69_run32 :=
  run_from_eq row27679Orientation.signs 32 5 0x71baa1b8b1a781a7a152a8215296a17552737532957175ba75965296b543763295715471927075ba82732173b79032709740b084b1938073b54391439043804354717341704154314031 box27679_7_gram69_run0_eq (box27679_7_gram69_run32_eq)

def box27679_7_gram69 : Tree 12 := .close 37 0x71baa1b8b1a781a7a152a8215296a17552737532957175ba75965296b543763295715471927075ba82732173b79032709740b084b1938073b54391439043804354717341704154314031
private theorem box27679_7_gram69_checked : box27679_7_gram69.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram68_left = true :=
  Tree.checkToFrom_close_eq box27679_7_gram69_run (by decide +kernel)

private def box27679_7_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram68_right.bind (run row27679Orientation.signs 32 0x71baa1b8b1a7a152b1905296a175b08452737532957175ba75965296b543763295715471b790b490927075baa897b084217397419831b790b49032709740b084b193819384739843b5439143904380435471734170414031))).map Grid.toRows)
private def box27679_7_gram70_run0 : Option (Grid 12) := box27679_7_gram70_run0Rows.map Grid.ofRows
private theorem box27679_7_gram70_run0_eq : (box27679_7_gram68_right.bind (run row27679Orientation.signs 32 0x71baa1b8b1a7a152b1905296a175b08452737532957175ba75965296b543763295715471b790b490927075baa897b084217397419831b790b49032709740b084b193819384739843b5439143904380435471734170414031)) = box27679_7_gram70_run0 := by decide +kernel

private def box27679_7_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram70_run0.bind (run row27679Orientation.signs 12 0x71baa1b8b1a7a152b1905296a175b08452737532957175ba))).map Grid.toRows)
private def box27679_7_gram70_run32 : Option (Grid 12) := box27679_7_gram70_run32Rows.map Grid.ofRows
private theorem box27679_7_gram70_run32_eq : (box27679_7_gram70_run0.bind (run row27679Orientation.signs 12 0x71baa1b8b1a7a152b1905296a175b08452737532957175ba)) = box27679_7_gram70_run32 := by decide +kernel

private theorem box27679_7_gram70_run : box27679_7_gram68_right.bind (run row27679Orientation.signs 44 0x71baa1b8b1a7a152b1905296a175b08452737532957175ba75965296b543763295715471b790b490927075baa897b084217397419831b790b49032709740b084b193819384739843b5439143904380435471734170414031) = box27679_7_gram70_run32 :=
  run_from_eq row27679Orientation.signs 32 12 0x71baa1b8b1a7a152b1905296a175b08452737532957175ba75965296b543763295715471b790b490927075baa897b084217397419831b790b49032709740b084b193819384739843b5439143904380435471734170414031 box27679_7_gram70_run0_eq (box27679_7_gram70_run32_eq)

def box27679_7_gram70 : Tree 12 := .close 44 0x71baa1b8b1a7a152b1905296a175b08452737532957175ba75965296b543763295715471b790b490927075baa897b084217397419831b790b49032709740b084b193819384739843b5439143904380435471734170414031
private theorem box27679_7_gram70_checked : box27679_7_gram70.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram68_right = true :=
  Tree.checkToFrom_close_eq box27679_7_gram70_run (by decide +kernel)

def box27679_7_gram68 : Tree 12 := .split 1 0xb490 3 4 (161538471108850) box27679_7_gram69 box27679_7_gram70
private theorem box27679_7_gram68_checked : box27679_7_gram68.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram64_right = true :=
  Tree.checkToFrom_split_eq box27679_7_gram68_run box27679_7_gram68_left_eq box27679_7_gram68_right_eq box27679_7_gram69_checked box27679_7_gram70_checked

def box27679_7_gram64 : Tree 12 := .split 6 0xb083b3849043804354314031 1 7 (-109803539974405) box27679_7_gram65 box27679_7_gram68
private theorem box27679_7_gram64_checked : box27679_7_gram64.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram56_right = true :=
  Tree.checkToFrom_split_eq box27679_7_gram64_run box27679_7_gram64_left_eq box27679_7_gram64_right_eq box27679_7_gram65_checked box27679_7_gram68_checked

def box27679_7_gram56 : Tree 12 := .split 0 0x0 3 4 (156515704521614) box27679_7_gram57 box27679_7_gram64
theorem box27679_7_gram56_checked : box27679_7_gram56.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram50_right = true :=
  Tree.checkToFrom_split_eq box27679_7_gram56_run box27679_7_gram56_left_eq box27679_7_gram56_right_eq box27679_7_gram57_checked box27679_7_gram64_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
