module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.Bounds

/-! # Gram checks for row 19941 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_19_gram229_run : box19941_19_gram195_right.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram195_right :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram195_right

private def box19941_19_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram195_right 0 0 1 11 (92719166090920) false).map Grid.toRows)
private def box19941_19_gram229_left : Option (Grid 12) := box19941_19_gram229_leftRows.map Grid.ofRows
private theorem box19941_19_gram229_left_eq : splitChild? row19941Orientation.signs box19941_19_gram195_right 0 0 1 11 (92719166090920) false = box19941_19_gram229_left := by decide +kernel

private def box19941_19_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram195_right 0 0 1 11 (92719166090920) true).map Grid.toRows)
private def box19941_19_gram229_right : Option (Grid 12) := box19941_19_gram229_rightRows.map Grid.ofRows
private theorem box19941_19_gram229_right_eq : splitChild? row19941Orientation.signs box19941_19_gram195_right 0 0 1 11 (92719166090920) true = box19941_19_gram229_right := by decide +kernel

private def box19941_19_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram229_left.bind (run row19941Orientation.signs 1 0xb251))).map Grid.toRows)
private def box19941_19_gram230_run0 : Option (Grid 12) := box19941_19_gram230_run0Rows.map Grid.ofRows
private theorem box19941_19_gram230_run0_eq : (box19941_19_gram229_left.bind (run row19941Orientation.signs 1 0xb251)) = box19941_19_gram230_run0 := by decide +kernel

private theorem box19941_19_gram230_run : box19941_19_gram229_left.bind (run row19941Orientation.signs 1 0xb251) = box19941_19_gram230_run0 :=
  box19941_19_gram230_run0_eq

private def box19941_19_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram230_run0 0 0 3 11 (-92719166090921) false).map Grid.toRows)
private def box19941_19_gram230_left : Option (Grid 12) := box19941_19_gram230_leftRows.map Grid.ofRows
private theorem box19941_19_gram230_left_eq : splitChild? row19941Orientation.signs box19941_19_gram230_run0 0 0 3 11 (-92719166090921) false = box19941_19_gram230_left := by decide +kernel

private def box19941_19_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram230_run0 0 0 3 11 (-92719166090921) true).map Grid.toRows)
private def box19941_19_gram230_right : Option (Grid 12) := box19941_19_gram230_rightRows.map Grid.ofRows
private theorem box19941_19_gram230_right_eq : splitChild? row19941Orientation.signs box19941_19_gram230_run0 0 0 3 11 (-92719166090921) true = box19941_19_gram230_right := by decide +kernel

private def box19941_19_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram230_left.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_19_gram231_run0 : Option (Grid 12) := box19941_19_gram231_run0Rows.map Grid.ofRows
private theorem box19941_19_gram231_run0_eq : (box19941_19_gram230_left.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_19_gram231_run0 := by decide +kernel

private theorem box19941_19_gram231_run : box19941_19_gram230_left.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_19_gram231_run0 :=
  box19941_19_gram231_run0_eq

private def box19941_19_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram231_run0 0 0 4 11 (92719166090920) false).map Grid.toRows)
private def box19941_19_gram231_left : Option (Grid 12) := box19941_19_gram231_leftRows.map Grid.ofRows
private theorem box19941_19_gram231_left_eq : splitChild? row19941Orientation.signs box19941_19_gram231_run0 0 0 4 11 (92719166090920) false = box19941_19_gram231_left := by decide +kernel

private def box19941_19_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram231_run0 0 0 4 11 (92719166090920) true).map Grid.toRows)
private def box19941_19_gram231_right : Option (Grid 12) := box19941_19_gram231_rightRows.map Grid.ofRows
private theorem box19941_19_gram231_right_eq : splitChild? row19941Orientation.signs box19941_19_gram231_run0 0 0 4 11 (92719166090920) true = box19941_19_gram231_right := by decide +kernel

private def box19941_19_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram231_left.bind (run row19941Orientation.signs 4 0x75baa2b5a5b454b1))).map Grid.toRows)
private def box19941_19_gram232_run0 : Option (Grid 12) := box19941_19_gram232_run0Rows.map Grid.ofRows
private theorem box19941_19_gram232_run0_eq : (box19941_19_gram231_left.bind (run row19941Orientation.signs 4 0x75baa2b5a5b454b1)) = box19941_19_gram232_run0 := by decide +kernel

private theorem box19941_19_gram232_run : box19941_19_gram231_left.bind (run row19941Orientation.signs 4 0x75baa2b5a5b454b1) = box19941_19_gram232_run0 :=
  box19941_19_gram232_run0_eq

private def box19941_19_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram232_run0 0 0 1 11 (81242858479228) false).map Grid.toRows)
private def box19941_19_gram232_left : Option (Grid 12) := box19941_19_gram232_leftRows.map Grid.ofRows
private theorem box19941_19_gram232_left_eq : splitChild? row19941Orientation.signs box19941_19_gram232_run0 0 0 1 11 (81242858479228) false = box19941_19_gram232_left := by decide +kernel

private def box19941_19_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram232_run0 0 0 1 11 (81242858479228) true).map Grid.toRows)
private def box19941_19_gram232_right : Option (Grid 12) := box19941_19_gram232_rightRows.map Grid.ofRows
private theorem box19941_19_gram232_right_eq : splitChild? row19941Orientation.signs box19941_19_gram232_run0 0 0 1 11 (81242858479228) true = box19941_19_gram232_right := by decide +kernel

private def box19941_19_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram232_left.bind (run row19941Orientation.signs 32 0x743143b04370b31074ba71baa1b7b1a7b7a474b140b1b7a1b741b031703174ba71bab754b07374b1703175ba74ba71ba70b4b75475ba74baa5b4a1b4b75474b154b1b051b731))).map Grid.toRows)
private def box19941_19_gram233_run0 : Option (Grid 12) := box19941_19_gram233_run0Rows.map Grid.ofRows
private theorem box19941_19_gram233_run0_eq : (box19941_19_gram232_left.bind (run row19941Orientation.signs 32 0x743143b04370b31074ba71baa1b7b1a7b7a474b140b1b7a1b741b031703174ba71bab754b07374b1703175ba74ba71ba70b4b75475ba74baa5b4a1b4b75474b154b1b051b731)) = box19941_19_gram233_run0 := by decide +kernel

private def box19941_19_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram233_run0.bind (run row19941Orientation.signs 3 0x743143b04370))).map Grid.toRows)
private def box19941_19_gram233_run32 : Option (Grid 12) := box19941_19_gram233_run32Rows.map Grid.ofRows
private theorem box19941_19_gram233_run32_eq : (box19941_19_gram233_run0.bind (run row19941Orientation.signs 3 0x743143b04370)) = box19941_19_gram233_run32 := by decide +kernel

private theorem box19941_19_gram233_run : box19941_19_gram232_left.bind (run row19941Orientation.signs 35 0x743143b04370b31074ba71baa1b7b1a7b7a474b140b1b7a1b741b031703174ba71bab754b07374b1703175ba74ba71ba70b4b75475ba74baa5b4a1b4b75474b154b1b051b731) = box19941_19_gram233_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x743143b04370b31074ba71baa1b7b1a7b7a474b140b1b7a1b741b031703174ba71bab754b07374b1703175ba74ba71ba70b4b75475ba74baa5b4a1b4b75474b154b1b051b731 box19941_19_gram233_run0_eq (box19941_19_gram233_run32_eq)

def box19941_19_gram233 : Tree 12 := .close 35 0x743143b04370b31074ba71baa1b7b1a7b7a474b140b1b7a1b741b031703174ba71bab754b07374b1703175ba74ba71ba70b4b75475ba74baa5b4a1b4b75474b154b1b051b731
private theorem box19941_19_gram233_checked : box19941_19_gram233.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram232_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram233_run (by decide +kernel)

private def box19941_19_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram232_right.bind (run row19941Orientation.signs 32 0xb6535362653263b03210b6a765a7219675b461b492a4a974b6749174a263a2534253a6b174b164b192b1b6714371b7417541423161b0637074baa3b7b6a7a276b26597b461b460b491a4b974a974a67464b1b67143717251b7417541612074bab6a7a6746052653274b164b150b140b1b7a1b671b74172306320612074ba617575b4b073605250b1b741703174ba71bab754b073a5b170816571435175ba74ba71baa5b4a1b487b381b3b65274b154b1b051b731))).map Grid.toRows)
private def box19941_19_gram234_run0 : Option (Grid 12) := box19941_19_gram234_run0Rows.map Grid.ofRows
private theorem box19941_19_gram234_run0_eq : (box19941_19_gram232_right.bind (run row19941Orientation.signs 32 0xb6535362653263b03210b6a765a7219675b461b492a4a974b6749174a263a2534253a6b174b164b192b1b6714371b7417541423161b0637074baa3b7b6a7a276b26597b461b460b491a4b974a974a67464b1b67143717251b7417541612074bab6a7a6746052653274b164b150b140b1b7a1b671b74172306320612074ba617575b4b073605250b1b741703174ba71bab754b073a5b170816571435175ba74ba71baa5b4a1b487b381b3b65274b154b1b051b731)) = box19941_19_gram234_run0 := by decide +kernel

private def box19941_19_gram234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram234_run0.bind (run row19941Orientation.signs 32 0xb6535362653263b03210b6a765a7219675b461b492a4a974b6749174a263a2534253a6b174b164b192b1b6714371b7417541423161b0637074baa3b7b6a7a276b26597b461b460b491a4b974a974a67464b1b67143717251b7417541612074bab6a7a6746052653274b164b150b140b1b7a1b671))).map Grid.toRows)
private def box19941_19_gram234_run32 : Option (Grid 12) := box19941_19_gram234_run32Rows.map Grid.ofRows
private theorem box19941_19_gram234_run32_eq : (box19941_19_gram234_run0.bind (run row19941Orientation.signs 32 0xb6535362653263b03210b6a765a7219675b461b492a4a974b6749174a263a2534253a6b174b164b192b1b6714371b7417541423161b0637074baa3b7b6a7a276b26597b461b460b491a4b974a974a67464b1b67143717251b7417541612074bab6a7a6746052653274b164b150b140b1b7a1b671)) = box19941_19_gram234_run32 := by decide +kernel

private def box19941_19_gram234_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram234_run32.bind (run row19941Orientation.signs 26 0xb6535362653263b03210b6a765a7219675b461b492a4a974b6749174a263a2534253a6b174b164b192b1b6714371b74175414231))).map Grid.toRows)
private def box19941_19_gram234_run64 : Option (Grid 12) := box19941_19_gram234_run64Rows.map Grid.ofRows
private theorem box19941_19_gram234_run64_eq : (box19941_19_gram234_run32.bind (run row19941Orientation.signs 26 0xb6535362653263b03210b6a765a7219675b461b492a4a974b6749174a263a2534253a6b174b164b192b1b6714371b74175414231)) = box19941_19_gram234_run64 := by decide +kernel

private theorem box19941_19_gram234_run : box19941_19_gram232_right.bind (run row19941Orientation.signs 90 0xb6535362653263b03210b6a765a7219675b461b492a4a974b6749174a263a2534253a6b174b164b192b1b6714371b7417541423161b0637074baa3b7b6a7a276b26597b461b460b491a4b974a974a67464b1b67143717251b7417541612074bab6a7a6746052653274b164b150b140b1b7a1b671b74172306320612074ba617575b4b073605250b1b741703174ba71bab754b073a5b170816571435175ba74ba71baa5b4a1b487b381b3b65274b154b1b051b731) = box19941_19_gram234_run64 :=
  run_from_eq row19941Orientation.signs 32 58 0xb6535362653263b03210b6a765a7219675b461b492a4a974b6749174a263a2534253a6b174b164b192b1b6714371b7417541423161b0637074baa3b7b6a7a276b26597b461b460b491a4b974a974a67464b1b67143717251b7417541612074bab6a7a6746052653274b164b150b140b1b7a1b671b74172306320612074ba617575b4b073605250b1b741703174ba71bab754b073a5b170816571435175ba74ba71baa5b4a1b487b381b3b65274b154b1b051b731 box19941_19_gram234_run0_eq (run_from_eq row19941Orientation.signs 32 26 0xb6535362653263b03210b6a765a7219675b461b492a4a974b6749174a263a2534253a6b174b164b192b1b6714371b7417541423161b0637074baa3b7b6a7a276b26597b461b460b491a4b974a974a67464b1b67143717251b7417541612074bab6a7a6746052653274b164b150b140b1b7a1b671 box19941_19_gram234_run32_eq (box19941_19_gram234_run64_eq))

def box19941_19_gram234 : Tree 12 := .close 90 0xb6535362653263b03210b6a765a7219675b461b492a4a974b6749174a263a2534253a6b174b164b192b1b6714371b7417541423161b0637074baa3b7b6a7a276b26597b461b460b491a4b974a974a67464b1b67143717251b7417541612074bab6a7a6746052653274b164b150b140b1b7a1b671b74172306320612074ba617575b4b073605250b1b741703174ba71bab754b073a5b170816571435175ba74ba71baa5b4a1b487b381b3b65274b154b1b051b731
private theorem box19941_19_gram234_checked : box19941_19_gram234.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram232_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram234_run (by decide +kernel)

def box19941_19_gram232 : Tree 12 := .split 4 0x75baa2b5a5b454b1 1 11 (81242858479228) box19941_19_gram233 box19941_19_gram234
private theorem box19941_19_gram232_checked : box19941_19_gram232.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram231_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram232_run box19941_19_gram232_left_eq box19941_19_gram232_right_eq box19941_19_gram233_checked box19941_19_gram234_checked

private def box19941_19_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram231_right.bind (run row19941Orientation.signs 9 0xb7a474b1b7a1b74174ba71bab74174baa1b4))).map Grid.toRows)
private def box19941_19_gram235_run0 : Option (Grid 12) := box19941_19_gram235_run0Rows.map Grid.ofRows
private theorem box19941_19_gram235_run0_eq : (box19941_19_gram231_right.bind (run row19941Orientation.signs 9 0xb7a474b1b7a1b74174ba71bab74174baa1b4)) = box19941_19_gram235_run0 := by decide +kernel

private theorem box19941_19_gram235_run : box19941_19_gram231_right.bind (run row19941Orientation.signs 9 0xb7a474b1b7a1b74174ba71bab74174baa1b4) = box19941_19_gram235_run0 :=
  box19941_19_gram235_run0_eq

def box19941_19_gram235 : Tree 12 := .close 9 0xb7a474b1b7a1b74174ba71bab74174baa1b4
private theorem box19941_19_gram235_checked : box19941_19_gram235.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram231_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram235_run (by decide +kernel)

def box19941_19_gram231 : Tree 12 := .split 2 0x74bab731 4 11 (92719166090920) box19941_19_gram232 box19941_19_gram235
private theorem box19941_19_gram231_checked : box19941_19_gram231.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram230_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram231_run box19941_19_gram231_left_eq box19941_19_gram231_right_eq box19941_19_gram232_checked box19941_19_gram235_checked

private def box19941_19_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram230_right.bind (run row19941Orientation.signs 5 0x21b3b253215353b1b231))).map Grid.toRows)
private def box19941_19_gram236_run0 : Option (Grid 12) := box19941_19_gram236_run0Rows.map Grid.ofRows
private theorem box19941_19_gram236_run0_eq : (box19941_19_gram230_right.bind (run row19941Orientation.signs 5 0x21b3b253215353b1b231)) = box19941_19_gram236_run0 := by decide +kernel

private theorem box19941_19_gram236_run : box19941_19_gram230_right.bind (run row19941Orientation.signs 5 0x21b3b253215353b1b231) = box19941_19_gram236_run0 :=
  box19941_19_gram236_run0_eq

def box19941_19_gram236 : Tree 12 := .close 5 0x21b3b253215353b1b231
private theorem box19941_19_gram236_checked : box19941_19_gram236.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram230_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram236_run (by decide +kernel)

def box19941_19_gram230 : Tree 12 := .split 1 0xb251 3 11 (-92719166090921) box19941_19_gram231 box19941_19_gram236
private theorem box19941_19_gram230_checked : box19941_19_gram230.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram229_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram230_run box19941_19_gram230_left_eq box19941_19_gram230_right_eq box19941_19_gram231_checked box19941_19_gram236_checked

private def box19941_19_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram229_right.bind (run row19941Orientation.signs 4 0xa5b1a1b4b251b051))).map Grid.toRows)
private def box19941_19_gram237_run0 : Option (Grid 12) := box19941_19_gram237_run0Rows.map Grid.ofRows
private theorem box19941_19_gram237_run0_eq : (box19941_19_gram229_right.bind (run row19941Orientation.signs 4 0xa5b1a1b4b251b051)) = box19941_19_gram237_run0 := by decide +kernel

private theorem box19941_19_gram237_run : box19941_19_gram229_right.bind (run row19941Orientation.signs 4 0xa5b1a1b4b251b051) = box19941_19_gram237_run0 :=
  box19941_19_gram237_run0_eq

private def box19941_19_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram237_run0 0 0 3 11 (-92719166090921) false).map Grid.toRows)
private def box19941_19_gram237_left : Option (Grid 12) := box19941_19_gram237_leftRows.map Grid.ofRows
private theorem box19941_19_gram237_left_eq : splitChild? row19941Orientation.signs box19941_19_gram237_run0 0 0 3 11 (-92719166090921) false = box19941_19_gram237_left := by decide +kernel

private def box19941_19_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram237_run0 0 0 3 11 (-92719166090921) true).map Grid.toRows)
private def box19941_19_gram237_right : Option (Grid 12) := box19941_19_gram237_rightRows.map Grid.ofRows
private theorem box19941_19_gram237_right_eq : splitChild? row19941Orientation.signs box19941_19_gram237_run0 0 0 3 11 (-92719166090921) true = box19941_19_gram237_right := by decide +kernel

private def box19941_19_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram237_left.bind (run row19941Orientation.signs 5 0xb073708174ba81b3b731))).map Grid.toRows)
private def box19941_19_gram238_run0 : Option (Grid 12) := box19941_19_gram238_run0Rows.map Grid.ofRows
private theorem box19941_19_gram238_run0_eq : (box19941_19_gram237_left.bind (run row19941Orientation.signs 5 0xb073708174ba81b3b731)) = box19941_19_gram238_run0 := by decide +kernel

private theorem box19941_19_gram238_run : box19941_19_gram237_left.bind (run row19941Orientation.signs 5 0xb073708174ba81b3b731) = box19941_19_gram238_run0 :=
  box19941_19_gram238_run0_eq

private def box19941_19_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram238_run0 0 0 4 11 (92719166090920) false).map Grid.toRows)
private def box19941_19_gram238_left : Option (Grid 12) := box19941_19_gram238_leftRows.map Grid.ofRows
private theorem box19941_19_gram238_left_eq : splitChild? row19941Orientation.signs box19941_19_gram238_run0 0 0 4 11 (92719166090920) false = box19941_19_gram238_left := by decide +kernel

private def box19941_19_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram238_run0 0 0 4 11 (92719166090920) true).map Grid.toRows)
private def box19941_19_gram238_right : Option (Grid 12) := box19941_19_gram238_rightRows.map Grid.ofRows
private theorem box19941_19_gram238_right_eq : splitChild? row19941Orientation.signs box19941_19_gram238_run0 0 0 4 11 (92719166090920) true = box19941_19_gram238_right := by decide +kernel

private def box19941_19_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram238_left.bind (run row19941Orientation.signs 7 0x74bab754b073435175b470b454b1))).map Grid.toRows)
private def box19941_19_gram239_run0 : Option (Grid 12) := box19941_19_gram239_run0Rows.map Grid.ofRows
private theorem box19941_19_gram239_run0_eq : (box19941_19_gram238_left.bind (run row19941Orientation.signs 7 0x74bab754b073435175b470b454b1)) = box19941_19_gram239_run0 := by decide +kernel

private theorem box19941_19_gram239_run : box19941_19_gram238_left.bind (run row19941Orientation.signs 7 0x74bab754b073435175b470b454b1) = box19941_19_gram239_run0 :=
  box19941_19_gram239_run0_eq

private def box19941_19_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram239_run0 0 0 1 11 (104195473702612) false).map Grid.toRows)
private def box19941_19_gram239_left : Option (Grid 12) := box19941_19_gram239_leftRows.map Grid.ofRows
private theorem box19941_19_gram239_left_eq : splitChild? row19941Orientation.signs box19941_19_gram239_run0 0 0 1 11 (104195473702612) false = box19941_19_gram239_left := by decide +kernel

private def box19941_19_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram239_run0 0 0 1 11 (104195473702612) true).map Grid.toRows)
private def box19941_19_gram239_right : Option (Grid 12) := box19941_19_gram239_rightRows.map Grid.ofRows
private theorem box19941_19_gram239_right_eq : splitChild? row19941Orientation.signs box19941_19_gram239_run0 0 0 1 11 (104195473702612) true = box19941_19_gram239_right := by decide +kernel

private def box19941_19_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram239_left.bind (run row19941Orientation.signs 32 0xb3a7a365653263b0b630b6a7637575b460b4a674b632653264b074bab6a7637575b46532b671b74174ba637575b46532b74174ba637575b4a6536532b7414031632074ba60526532a5b143714351b741632074ba71baa1b4a354b253605254b150b1b251b051b741))).map Grid.toRows)
private def box19941_19_gram240_run0 : Option (Grid 12) := box19941_19_gram240_run0Rows.map Grid.ofRows
private theorem box19941_19_gram240_run0_eq : (box19941_19_gram239_left.bind (run row19941Orientation.signs 32 0xb3a7a365653263b0b630b6a7637575b460b4a674b632653264b074bab6a7637575b46532b671b74174ba637575b46532b74174ba637575b4a6536532b7414031632074ba60526532a5b143714351b741632074ba71baa1b4a354b253605254b150b1b251b051b741)) = box19941_19_gram240_run0 := by decide +kernel

private def box19941_19_gram240_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram240_run0.bind (run row19941Orientation.signs 20 0xb3a7a365653263b0b630b6a7637575b460b4a674b632653264b074bab6a7637575b46532b671b741))).map Grid.toRows)
private def box19941_19_gram240_run32 : Option (Grid 12) := box19941_19_gram240_run32Rows.map Grid.ofRows
private theorem box19941_19_gram240_run32_eq : (box19941_19_gram240_run0.bind (run row19941Orientation.signs 20 0xb3a7a365653263b0b630b6a7637575b460b4a674b632653264b074bab6a7637575b46532b671b741)) = box19941_19_gram240_run32 := by decide +kernel

private theorem box19941_19_gram240_run : box19941_19_gram239_left.bind (run row19941Orientation.signs 52 0xb3a7a365653263b0b630b6a7637575b460b4a674b632653264b074bab6a7637575b46532b671b74174ba637575b46532b74174ba637575b4a6536532b7414031632074ba60526532a5b143714351b741632074ba71baa1b4a354b253605254b150b1b251b051b741) = box19941_19_gram240_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0xb3a7a365653263b0b630b6a7637575b460b4a674b632653264b074bab6a7637575b46532b671b74174ba637575b46532b74174ba637575b4a6536532b7414031632074ba60526532a5b143714351b741632074ba71baa1b4a354b253605254b150b1b251b051b741 box19941_19_gram240_run0_eq (box19941_19_gram240_run32_eq)

def box19941_19_gram240 : Tree 12 := .close 52 0xb3a7a365653263b0b630b6a7637575b460b4a674b632653264b074bab6a7637575b46532b671b74174ba637575b46532b74174ba637575b4a6536532b7414031632074ba60526532a5b143714351b741632074ba71baa1b4a354b253605254b150b1b251b051b741
private theorem box19941_19_gram240_checked : box19941_19_gram240.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram239_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram240_run (by decide +kernel)

private def box19941_19_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram239_right.bind (run row19941Orientation.signs 32 0xb1a6a1b561b561b4a6b3a563b653a653653264b063b06052b632b6a7637560b3a653b253653250b1b671b34143bab6a76375b073a6536152653263756532b341632075b4a35460526532a5b150b14351632074ba43bab073605254b150b1b051b341b731))).map Grid.toRows)
private def box19941_19_gram241_run0 : Option (Grid 12) := box19941_19_gram241_run0Rows.map Grid.ofRows
private theorem box19941_19_gram241_run0_eq : (box19941_19_gram239_right.bind (run row19941Orientation.signs 32 0xb1a6a1b561b561b4a6b3a563b653a653653264b063b06052b632b6a7637560b3a653b253653250b1b671b34143bab6a76375b073a6536152653263756532b341632075b4a35460526532a5b150b14351632074ba43bab073605254b150b1b051b341b731)) = box19941_19_gram241_run0 := by decide +kernel

private def box19941_19_gram241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram241_run0.bind (run row19941Orientation.signs 18 0xb1a6a1b561b561b4a6b3a563b653a653653264b063b06052b632b6a7637560b3a653b253))).map Grid.toRows)
private def box19941_19_gram241_run32 : Option (Grid 12) := box19941_19_gram241_run32Rows.map Grid.ofRows
private theorem box19941_19_gram241_run32_eq : (box19941_19_gram241_run0.bind (run row19941Orientation.signs 18 0xb1a6a1b561b561b4a6b3a563b653a653653264b063b06052b632b6a7637560b3a653b253)) = box19941_19_gram241_run32 := by decide +kernel

private theorem box19941_19_gram241_run : box19941_19_gram239_right.bind (run row19941Orientation.signs 50 0xb1a6a1b561b561b4a6b3a563b653a653653264b063b06052b632b6a7637560b3a653b253653250b1b671b34143bab6a76375b073a6536152653263756532b341632075b4a35460526532a5b150b14351632074ba43bab073605254b150b1b051b341b731) = box19941_19_gram241_run32 :=
  run_from_eq row19941Orientation.signs 32 18 0xb1a6a1b561b561b4a6b3a563b653a653653264b063b06052b632b6a7637560b3a653b253653250b1b671b34143bab6a76375b073a6536152653263756532b341632075b4a35460526532a5b150b14351632074ba43bab073605254b150b1b051b341b731 box19941_19_gram241_run0_eq (box19941_19_gram241_run32_eq)

def box19941_19_gram241 : Tree 12 := .close 50 0xb1a6a1b561b561b4a6b3a563b653a653653264b063b06052b632b6a7637560b3a653b253653250b1b671b34143bab6a76375b073a6536152653263756532b341632075b4a35460526532a5b150b14351632074ba43bab073605254b150b1b051b341b731
private theorem box19941_19_gram241_checked : box19941_19_gram241.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram239_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram241_run (by decide +kernel)

def box19941_19_gram239 : Tree 12 := .split 7 0x74bab754b073435175b470b454b1 1 11 (104195473702612) box19941_19_gram240 box19941_19_gram241
private theorem box19941_19_gram239_checked : box19941_19_gram239.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram238_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram239_run box19941_19_gram239_left_eq box19941_19_gram239_right_eq box19941_19_gram240_checked box19941_19_gram241_checked

private def box19941_19_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram238_right.bind (run row19941Orientation.signs 32 0x7192729197619261726121306120321061b960b9b6a7219661b4b974b674a6749174907490626152653292b19081b741904164b074ba63b8b6a764a797b4b974a6749174605250b1b671b74174ba97b491a4a974b073b741703174ba71baa1b470b4b741))).map Grid.toRows)
private def box19941_19_gram242_run0 : Option (Grid 12) := box19941_19_gram242_run0Rows.map Grid.ofRows
private theorem box19941_19_gram242_run0_eq : (box19941_19_gram238_right.bind (run row19941Orientation.signs 32 0x7192729197619261726121306120321061b960b9b6a7219661b4b974b674a6749174907490626152653292b19081b741904164b074ba63b8b6a764a797b4b974a6749174605250b1b671b74174ba97b491a4a974b073b741703174ba71baa1b470b4b741)) = box19941_19_gram242_run0 := by decide +kernel

private def box19941_19_gram242_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram242_run0.bind (run row19941Orientation.signs 18 0x7192729197619261726121306120321061b960b9b6a7219661b4b974b674a67491749074))).map Grid.toRows)
private def box19941_19_gram242_run32 : Option (Grid 12) := box19941_19_gram242_run32Rows.map Grid.ofRows
private theorem box19941_19_gram242_run32_eq : (box19941_19_gram242_run0.bind (run row19941Orientation.signs 18 0x7192729197619261726121306120321061b960b9b6a7219661b4b974b674a67491749074)) = box19941_19_gram242_run32 := by decide +kernel

private theorem box19941_19_gram242_run : box19941_19_gram238_right.bind (run row19941Orientation.signs 50 0x7192729197619261726121306120321061b960b9b6a7219661b4b974b674a6749174907490626152653292b19081b741904164b074ba63b8b6a764a797b4b974a6749174605250b1b671b74174ba97b491a4a974b073b741703174ba71baa1b470b4b741) = box19941_19_gram242_run32 :=
  run_from_eq row19941Orientation.signs 32 18 0x7192729197619261726121306120321061b960b9b6a7219661b4b974b674a6749174907490626152653292b19081b741904164b074ba63b8b6a764a797b4b974a6749174605250b1b671b74174ba97b491a4a974b073b741703174ba71baa1b470b4b741 box19941_19_gram242_run0_eq (box19941_19_gram242_run32_eq)

def box19941_19_gram242 : Tree 12 := .close 50 0x7192729197619261726121306120321061b960b9b6a7219661b4b974b674a6749174907490626152653292b19081b741904164b074ba63b8b6a764a797b4b974a6749174605250b1b671b74174ba97b491a4a974b073b741703174ba71baa1b470b4b741
private theorem box19941_19_gram242_checked : box19941_19_gram242.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram238_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram242_run (by decide +kernel)

def box19941_19_gram238 : Tree 12 := .split 5 0xb073708174ba81b3b731 4 11 (92719166090920) box19941_19_gram239 box19941_19_gram242
private theorem box19941_19_gram238_checked : box19941_19_gram238.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram237_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram238_run box19941_19_gram238_left_eq box19941_19_gram238_right_eq box19941_19_gram239_checked box19941_19_gram242_checked

private def box19941_19_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram237_right.bind (run row19941Orientation.signs 32 0x32baa276a365a5b372b3a653b2537253536265327531a3216320321021b5b25353626052a2b150212130321021b5b25353626532213063203210a2b521b5b253))).map Grid.toRows)
private def box19941_19_gram243_run0 : Option (Grid 12) := box19941_19_gram243_run0Rows.map Grid.ofRows
private theorem box19941_19_gram243_run0_eq : (box19941_19_gram237_right.bind (run row19941Orientation.signs 32 0x32baa276a365a5b372b3a653b2537253536265327531a3216320321021b5b25353626052a2b150212130321021b5b25353626532213063203210a2b521b5b253)) = box19941_19_gram243_run0 := by decide +kernel

private theorem box19941_19_gram243_run : box19941_19_gram237_right.bind (run row19941Orientation.signs 32 0x32baa276a365a5b372b3a653b2537253536265327531a3216320321021b5b25353626052a2b150212130321021b5b25353626532213063203210a2b521b5b253) = box19941_19_gram243_run0 :=
  box19941_19_gram243_run0_eq

def box19941_19_gram243 : Tree 12 := .close 32 0x32baa276a365a5b372b3a653b2537253536265327531a3216320321021b5b25353626052a2b150212130321021b5b25353626532213063203210a2b521b5b253
private theorem box19941_19_gram243_checked : box19941_19_gram243.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram237_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram243_run (by decide +kernel)

def box19941_19_gram237 : Tree 12 := .split 4 0xa5b1a1b4b251b051 3 11 (-92719166090921) box19941_19_gram238 box19941_19_gram243
private theorem box19941_19_gram237_checked : box19941_19_gram237.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram229_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram237_run box19941_19_gram237_left_eq box19941_19_gram237_right_eq box19941_19_gram238_checked box19941_19_gram243_checked

def box19941_19_gram229 : Tree 12 := .split 0 0x0 1 11 (92719166090920) box19941_19_gram230 box19941_19_gram237
theorem box19941_19_gram229_checked : box19941_19_gram229.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram195_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram229_run box19941_19_gram229_left_eq box19941_19_gram229_right_eq box19941_19_gram230_checked box19941_19_gram237_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
