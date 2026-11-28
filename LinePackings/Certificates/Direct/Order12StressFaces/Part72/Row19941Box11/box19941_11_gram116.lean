module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box11.Bounds

/-! # Gram checks for row 19941 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_11_gram116_run : box19941_11_gram2_right.bind (run row19941Orientation.signs 0 0x0) = box19941_11_gram2_right :=
  run_from_zero row19941Orientation.signs 0 box19941_11_gram2_right

private def box19941_11_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram2_right 0 0 1 11 (66143816184664) false).map Grid.toRows)
private def box19941_11_gram116_left : Option (Grid 12) := box19941_11_gram116_leftRows.map Grid.ofRows
private theorem box19941_11_gram116_left_eq : splitChild? row19941Orientation.signs box19941_11_gram2_right 0 0 1 11 (66143816184664) false = box19941_11_gram116_left := by decide +kernel

private def box19941_11_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram2_right 0 0 1 11 (66143816184664) true).map Grid.toRows)
private def box19941_11_gram116_right : Option (Grid 12) := box19941_11_gram116_rightRows.map Grid.ofRows
private theorem box19941_11_gram116_right_eq : splitChild? row19941Orientation.signs box19941_11_gram2_right 0 0 1 11 (66143816184664) true = box19941_11_gram116_right := by decide +kernel

private def box19941_11_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram116_left.bind (run row19941Orientation.signs 2 0x54b1b731))).map Grid.toRows)
private def box19941_11_gram117_run0 : Option (Grid 12) := box19941_11_gram117_run0Rows.map Grid.ofRows
private theorem box19941_11_gram117_run0_eq : (box19941_11_gram116_left.bind (run row19941Orientation.signs 2 0x54b1b731)) = box19941_11_gram117_run0 := by decide +kernel

private theorem box19941_11_gram117_run : box19941_11_gram116_left.bind (run row19941Orientation.signs 2 0x54b1b731) = box19941_11_gram117_run0 :=
  box19941_11_gram117_run0_eq

private def box19941_11_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram117_run0 0 0 3 11 (-159384271114962) false).map Grid.toRows)
private def box19941_11_gram117_left : Option (Grid 12) := box19941_11_gram117_leftRows.map Grid.ofRows
private theorem box19941_11_gram117_left_eq : splitChild? row19941Orientation.signs box19941_11_gram117_run0 0 0 3 11 (-159384271114962) false = box19941_11_gram117_left := by decide +kernel

private def box19941_11_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram117_run0 0 0 3 11 (-159384271114962) true).map Grid.toRows)
private def box19941_11_gram117_right : Option (Grid 12) := box19941_11_gram117_rightRows.map Grid.ofRows
private theorem box19941_11_gram117_right_eq : splitChild? row19941Orientation.signs box19941_11_gram117_run0 0 0 3 11 (-159384271114962) true = box19941_11_gram117_right := by decide +kernel

private def box19941_11_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram117_left.bind (run row19941Orientation.signs 13 0x2153536265322130632032102153536263756571754174bab731))).map Grid.toRows)
private def box19941_11_gram118_run0 : Option (Grid 12) := box19941_11_gram118_run0Rows.map Grid.ofRows
private theorem box19941_11_gram118_run0_eq : (box19941_11_gram117_left.bind (run row19941Orientation.signs 13 0x2153536265322130632032102153536263756571754174bab731)) = box19941_11_gram118_run0 := by decide +kernel

private theorem box19941_11_gram118_run : box19941_11_gram117_left.bind (run row19941Orientation.signs 13 0x2153536265322130632032102153536263756571754174bab731) = box19941_11_gram118_run0 :=
  box19941_11_gram118_run0_eq

def box19941_11_gram118 : Tree 12 := .close 13 0x2153536265322130632032102153536263756571754174bab731
private theorem box19941_11_gram118_checked : box19941_11_gram118.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram117_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram118_run (by decide +kernel)

private def box19941_11_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram117_right.bind (run row19941Orientation.signs 1 0x87b3))).map Grid.toRows)
private def box19941_11_gram119_run0 : Option (Grid 12) := box19941_11_gram119_run0Rows.map Grid.ofRows
private theorem box19941_11_gram119_run0_eq : (box19941_11_gram117_right.bind (run row19941Orientation.signs 1 0x87b3)) = box19941_11_gram119_run0 := by decide +kernel

private theorem box19941_11_gram119_run : box19941_11_gram117_right.bind (run row19941Orientation.signs 1 0x87b3) = box19941_11_gram119_run0 :=
  box19941_11_gram119_run0_eq

private def box19941_11_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram119_run0 0 0 4 11 (159384271114961) false).map Grid.toRows)
private def box19941_11_gram119_left : Option (Grid 12) := box19941_11_gram119_leftRows.map Grid.ofRows
private theorem box19941_11_gram119_left_eq : splitChild? row19941Orientation.signs box19941_11_gram119_run0 0 0 4 11 (159384271114961) false = box19941_11_gram119_left := by decide +kernel

private def box19941_11_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram119_run0 0 0 4 11 (159384271114961) true).map Grid.toRows)
private def box19941_11_gram119_right : Option (Grid 12) := box19941_11_gram119_rightRows.map Grid.ofRows
private theorem box19941_11_gram119_right_eq : splitChild? row19941Orientation.signs box19941_11_gram119_run0 0 0 4 11 (159384271114961) true = box19941_11_gram119_right := by decide +kernel

private def box19941_11_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram119_left.bind (run row19941Orientation.signs 2 0x74baa1b4))).map Grid.toRows)
private def box19941_11_gram120_run0 : Option (Grid 12) := box19941_11_gram120_run0Rows.map Grid.ofRows
private theorem box19941_11_gram120_run0_eq : (box19941_11_gram119_left.bind (run row19941Orientation.signs 2 0x74baa1b4)) = box19941_11_gram120_run0 := by decide +kernel

private theorem box19941_11_gram120_run : box19941_11_gram119_left.bind (run row19941Orientation.signs 2 0x74baa1b4) = box19941_11_gram120_run0 :=
  box19941_11_gram120_run0_eq

private def box19941_11_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram120_run0 0 0 3 11 (-136074157382388) false).map Grid.toRows)
private def box19941_11_gram120_left : Option (Grid 12) := box19941_11_gram120_leftRows.map Grid.ofRows
private theorem box19941_11_gram120_left_eq : splitChild? row19941Orientation.signs box19941_11_gram120_run0 0 0 3 11 (-136074157382388) false = box19941_11_gram120_left := by decide +kernel

private def box19941_11_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram120_run0 0 0 3 11 (-136074157382388) true).map Grid.toRows)
private def box19941_11_gram120_right : Option (Grid 12) := box19941_11_gram120_rightRows.map Grid.ofRows
private theorem box19941_11_gram120_right_eq : splitChild? row19941Orientation.signs box19941_11_gram120_run0 0 0 3 11 (-136074157382388) true = box19941_11_gram120_right := by decide +kernel

private def box19941_11_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram120_left.bind (run row19941Orientation.signs 4 0xb1a7b74174bab731))).map Grid.toRows)
private def box19941_11_gram121_run0 : Option (Grid 12) := box19941_11_gram121_run0Rows.map Grid.ofRows
private theorem box19941_11_gram121_run0_eq : (box19941_11_gram120_left.bind (run row19941Orientation.signs 4 0xb1a7b74174bab731)) = box19941_11_gram121_run0 := by decide +kernel

private theorem box19941_11_gram121_run : box19941_11_gram120_left.bind (run row19941Orientation.signs 4 0xb1a7b74174bab731) = box19941_11_gram121_run0 :=
  box19941_11_gram121_run0_eq

def box19941_11_gram121 : Tree 12 := .close 4 0xb1a7b74174bab731
private theorem box19941_11_gram121_checked : box19941_11_gram121.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram120_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram121_run (by decide +kernel)

private theorem box19941_11_gram122_run : box19941_11_gram120_right.bind (run row19941Orientation.signs 0 0x0) = box19941_11_gram120_right :=
  run_from_zero row19941Orientation.signs 0 box19941_11_gram120_right

private def box19941_11_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram120_right 0 0 1 11 (42833702452090) false).map Grid.toRows)
private def box19941_11_gram122_left : Option (Grid 12) := box19941_11_gram122_leftRows.map Grid.ofRows
private theorem box19941_11_gram122_left_eq : splitChild? row19941Orientation.signs box19941_11_gram120_right 0 0 1 11 (42833702452090) false = box19941_11_gram122_left := by decide +kernel

private def box19941_11_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram120_right 0 0 1 11 (42833702452090) true).map Grid.toRows)
private def box19941_11_gram122_right : Option (Grid 12) := box19941_11_gram122_rightRows.map Grid.ofRows
private theorem box19941_11_gram122_right_eq : splitChild? row19941Orientation.signs box19941_11_gram120_right 0 0 1 11 (42833702452090) true = box19941_11_gram122_right := by decide +kernel

private def box19941_11_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram122_left.bind (run row19941Orientation.signs 32 0x876575b4b7a486948753845364535362653253713240649885b784b754b743b774b542b58675b475637575b4b7a487b371b38453653243b140b1b7a185b754b774b5b475637575b4a1b4b7a487b3b073653270b1657143b774b5b47575b471b3b07370b1b7a175ba74ba74b5a1b471b37532a5b154b172b1b7a1b051b731))).map Grid.toRows)
private def box19941_11_gram123_run0 : Option (Grid 12) := box19941_11_gram123_run0Rows.map Grid.ofRows
private theorem box19941_11_gram123_run0_eq : (box19941_11_gram122_left.bind (run row19941Orientation.signs 32 0x876575b4b7a486948753845364535362653253713240649885b784b754b743b774b542b58675b475637575b4b7a487b371b38453653243b140b1b7a185b754b774b5b475637575b4a1b4b7a487b3b073653270b1657143b774b5b47575b471b3b07370b1b7a175ba74ba74b5a1b471b37532a5b154b172b1b7a1b051b731)) = box19941_11_gram123_run0 := by decide +kernel

private def box19941_11_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram123_run0.bind (run row19941Orientation.signs 31 0x876575b4b7a486948753845364535362653253713240649885b784b754b743b774b542b58675b475637575b4b7a487b371b38453653243b140b1b7a185b7))).map Grid.toRows)
private def box19941_11_gram123_run32 : Option (Grid 12) := box19941_11_gram123_run32Rows.map Grid.ofRows
private theorem box19941_11_gram123_run32_eq : (box19941_11_gram123_run0.bind (run row19941Orientation.signs 31 0x876575b4b7a486948753845364535362653253713240649885b784b754b743b774b542b58675b475637575b4b7a487b371b38453653243b140b1b7a185b7)) = box19941_11_gram123_run32 := by decide +kernel

private theorem box19941_11_gram123_run : box19941_11_gram122_left.bind (run row19941Orientation.signs 63 0x876575b4b7a486948753845364535362653253713240649885b784b754b743b774b542b58675b475637575b4b7a487b371b38453653243b140b1b7a185b754b774b5b475637575b4a1b4b7a487b3b073653270b1657143b774b5b47575b471b3b07370b1b7a175ba74ba74b5a1b471b37532a5b154b172b1b7a1b051b731) = box19941_11_gram123_run32 :=
  run_from_eq row19941Orientation.signs 32 31 0x876575b4b7a486948753845364535362653253713240649885b784b754b743b774b542b58675b475637575b4b7a487b371b38453653243b140b1b7a185b754b774b5b475637575b4a1b4b7a487b3b073653270b1657143b774b5b47575b471b3b07370b1b7a175ba74ba74b5a1b471b37532a5b154b172b1b7a1b051b731 box19941_11_gram123_run0_eq (box19941_11_gram123_run32_eq)

def box19941_11_gram123 : Tree 12 := .close 63 0x876575b4b7a486948753845364535362653253713240649885b784b754b743b774b542b58675b475637575b4b7a487b371b38453653243b140b1b7a185b754b774b5b475637575b4a1b4b7a487b3b073653270b1657143b774b5b47575b471b3b07370b1b7a175ba74ba74b5a1b471b37532a5b154b172b1b7a1b051b731
private theorem box19941_11_gram123_checked : box19941_11_gram123.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram122_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram123_run (by decide +kernel)

private def box19941_11_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram122_right.bind (run row19941Orientation.signs 8 0xb471b74174ba71baa1b4b7a474b1b731))).map Grid.toRows)
private def box19941_11_gram124_run0 : Option (Grid 12) := box19941_11_gram124_run0Rows.map Grid.ofRows
private theorem box19941_11_gram124_run0_eq : (box19941_11_gram122_right.bind (run row19941Orientation.signs 8 0xb471b74174ba71baa1b4b7a474b1b731)) = box19941_11_gram124_run0 := by decide +kernel

private theorem box19941_11_gram124_run : box19941_11_gram122_right.bind (run row19941Orientation.signs 8 0xb471b74174ba71baa1b4b7a474b1b731) = box19941_11_gram124_run0 :=
  box19941_11_gram124_run0_eq

def box19941_11_gram124 : Tree 12 := .close 8 0xb471b74174ba71baa1b4b7a474b1b731
private theorem box19941_11_gram124_checked : box19941_11_gram124.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram122_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram124_run (by decide +kernel)

def box19941_11_gram122 : Tree 12 := .split 0 0x0 1 11 (42833702452090) box19941_11_gram123 box19941_11_gram124
private theorem box19941_11_gram122_checked : box19941_11_gram122.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram120_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram122_run box19941_11_gram122_left_eq box19941_11_gram122_right_eq box19941_11_gram123_checked box19941_11_gram124_checked

def box19941_11_gram120 : Tree 12 := .split 2 0x74baa1b4 3 11 (-136074157382388) box19941_11_gram121 box19941_11_gram122
private theorem box19941_11_gram120_checked : box19941_11_gram120.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram119_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram120_run box19941_11_gram120_left_eq box19941_11_gram120_right_eq box19941_11_gram121_checked box19941_11_gram122_checked

private def box19941_11_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram119_right.bind (run row19941Orientation.signs 8 0x708484b074ba54b1b051b731a1b4b1a4))).map Grid.toRows)
private def box19941_11_gram125_run0 : Option (Grid 12) := box19941_11_gram125_run0Rows.map Grid.ofRows
private theorem box19941_11_gram125_run0_eq : (box19941_11_gram119_right.bind (run row19941Orientation.signs 8 0x708484b074ba54b1b051b731a1b4b1a4)) = box19941_11_gram125_run0 := by decide +kernel

private theorem box19941_11_gram125_run : box19941_11_gram119_right.bind (run row19941Orientation.signs 8 0x708484b074ba54b1b051b731a1b4b1a4) = box19941_11_gram125_run0 :=
  box19941_11_gram125_run0_eq

private def box19941_11_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram125_run0 0 0 3 11 (-136074157382388) false).map Grid.toRows)
private def box19941_11_gram125_left : Option (Grid 12) := box19941_11_gram125_leftRows.map Grid.ofRows
private theorem box19941_11_gram125_left_eq : splitChild? row19941Orientation.signs box19941_11_gram125_run0 0 0 3 11 (-136074157382388) false = box19941_11_gram125_left := by decide +kernel

private def box19941_11_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram125_run0 0 0 3 11 (-136074157382388) true).map Grid.toRows)
private def box19941_11_gram125_right : Option (Grid 12) := box19941_11_gram125_rightRows.map Grid.ofRows
private theorem box19941_11_gram125_right_eq : splitChild? row19941Orientation.signs box19941_11_gram125_run0 0 0 3 11 (-136074157382388) true = box19941_11_gram125_right := by decide +kernel

private def box19941_11_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram125_left.bind (run row19941Orientation.signs 18 0x8174817381434372745242717251754184b0874074ba71ba708487b3b073425343b1b731))).map Grid.toRows)
private def box19941_11_gram126_run0 : Option (Grid 12) := box19941_11_gram126_run0Rows.map Grid.ofRows
private theorem box19941_11_gram126_run0_eq : (box19941_11_gram125_left.bind (run row19941Orientation.signs 18 0x8174817381434372745242717251754184b0874074ba71ba708487b3b073425343b1b731)) = box19941_11_gram126_run0 := by decide +kernel

private theorem box19941_11_gram126_run : box19941_11_gram125_left.bind (run row19941Orientation.signs 18 0x8174817381434372745242717251754184b0874074ba71ba708487b3b073425343b1b731) = box19941_11_gram126_run0 :=
  box19941_11_gram126_run0_eq

def box19941_11_gram126 : Tree 12 := .close 18 0x8174817381434372745242717251754184b0874074ba71ba708487b3b073425343b1b731
private theorem box19941_11_gram126_checked : box19941_11_gram126.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram125_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram126_run (by decide +kernel)

private def box19941_11_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram125_right.bind (run row19941Orientation.signs 4 0x84b0708487b3b073))).map Grid.toRows)
private def box19941_11_gram127_run0 : Option (Grid 12) := box19941_11_gram127_run0Rows.map Grid.ofRows
private theorem box19941_11_gram127_run0_eq : (box19941_11_gram125_right.bind (run row19941Orientation.signs 4 0x84b0708487b3b073)) = box19941_11_gram127_run0 := by decide +kernel

private theorem box19941_11_gram127_run : box19941_11_gram125_right.bind (run row19941Orientation.signs 4 0x84b0708487b3b073) = box19941_11_gram127_run0 :=
  box19941_11_gram127_run0_eq

private def box19941_11_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram127_run0 0 0 4 11 (182694384847535) false).map Grid.toRows)
private def box19941_11_gram127_left : Option (Grid 12) := box19941_11_gram127_leftRows.map Grid.ofRows
private theorem box19941_11_gram127_left_eq : splitChild? row19941Orientation.signs box19941_11_gram127_run0 0 0 4 11 (182694384847535) false = box19941_11_gram127_left := by decide +kernel

private def box19941_11_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram127_run0 0 0 4 11 (182694384847535) true).map Grid.toRows)
private def box19941_11_gram127_right : Option (Grid 12) := box19941_11_gram127_rightRows.map Grid.ofRows
private theorem box19941_11_gram127_right_eq : splitChild? row19941Orientation.signs box19941_11_gram127_run0 0 0 4 11 (182694384847535) true = box19941_11_gram127_right := by decide +kernel

private def box19941_11_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram127_left.bind (run row19941Orientation.signs 5 0xb783b7a1874074baa1b4))).map Grid.toRows)
private def box19941_11_gram128_run0 : Option (Grid 12) := box19941_11_gram128_run0Rows.map Grid.ofRows
private theorem box19941_11_gram128_run0_eq : (box19941_11_gram127_left.bind (run row19941Orientation.signs 5 0xb783b7a1874074baa1b4)) = box19941_11_gram128_run0 := by decide +kernel

private theorem box19941_11_gram128_run : box19941_11_gram127_left.bind (run row19941Orientation.signs 5 0xb783b7a1874074baa1b4) = box19941_11_gram128_run0 :=
  box19941_11_gram128_run0_eq

def box19941_11_gram128 : Tree 12 := .close 5 0xb783b7a1874074baa1b4
private theorem box19941_11_gram128_checked : box19941_11_gram128.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram127_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram128_run (by decide +kernel)

private def box19941_11_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram127_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_11_gram129_run0 : Option (Grid 12) := box19941_11_gram129_run0Rows.map Grid.ofRows
private theorem box19941_11_gram129_run0_eq : (box19941_11_gram127_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_11_gram129_run0 := by decide +kernel

private theorem box19941_11_gram129_run : box19941_11_gram127_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_11_gram129_run0 :=
  box19941_11_gram129_run0_eq

def box19941_11_gram129 : Tree 12 := .close 1 0xb084
private theorem box19941_11_gram129_checked : box19941_11_gram129.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram127_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram129_run (by decide +kernel)

def box19941_11_gram127 : Tree 12 := .split 4 0x84b0708487b3b073 4 11 (182694384847535) box19941_11_gram128 box19941_11_gram129
private theorem box19941_11_gram127_checked : box19941_11_gram127.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram125_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram127_run box19941_11_gram127_left_eq box19941_11_gram127_right_eq box19941_11_gram128_checked box19941_11_gram129_checked

def box19941_11_gram125 : Tree 12 := .split 8 0x708484b074ba54b1b051b731a1b4b1a4 3 11 (-136074157382388) box19941_11_gram126 box19941_11_gram127
private theorem box19941_11_gram125_checked : box19941_11_gram125.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram119_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram125_run box19941_11_gram125_left_eq box19941_11_gram125_right_eq box19941_11_gram126_checked box19941_11_gram127_checked

def box19941_11_gram119 : Tree 12 := .split 1 0x87b3 4 11 (159384271114961) box19941_11_gram120 box19941_11_gram125
private theorem box19941_11_gram119_checked : box19941_11_gram119.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram117_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram119_run box19941_11_gram119_left_eq box19941_11_gram119_right_eq box19941_11_gram120_checked box19941_11_gram125_checked

def box19941_11_gram117 : Tree 12 := .split 2 0x54b1b731 3 11 (-159384271114962) box19941_11_gram118 box19941_11_gram119
private theorem box19941_11_gram117_checked : box19941_11_gram117.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram116_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram117_run box19941_11_gram117_left_eq box19941_11_gram117_right_eq box19941_11_gram118_checked box19941_11_gram119_checked

private def box19941_11_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram116_right.bind (run row19941Orientation.signs 3 0x74bab051b731))).map Grid.toRows)
private def box19941_11_gram130_run0 : Option (Grid 12) := box19941_11_gram130_run0Rows.map Grid.ofRows
private theorem box19941_11_gram130_run0_eq : (box19941_11_gram116_right.bind (run row19941Orientation.signs 3 0x74bab051b731)) = box19941_11_gram130_run0 := by decide +kernel

private theorem box19941_11_gram130_run : box19941_11_gram116_right.bind (run row19941Orientation.signs 3 0x74bab051b731) = box19941_11_gram130_run0 :=
  box19941_11_gram130_run0_eq

private def box19941_11_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram130_run0 0 0 3 11 (-159384271114962) false).map Grid.toRows)
private def box19941_11_gram130_left : Option (Grid 12) := box19941_11_gram130_leftRows.map Grid.ofRows
private theorem box19941_11_gram130_left_eq : splitChild? row19941Orientation.signs box19941_11_gram130_run0 0 0 3 11 (-159384271114962) false = box19941_11_gram130_left := by decide +kernel

private def box19941_11_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram130_run0 0 0 3 11 (-159384271114962) true).map Grid.toRows)
private def box19941_11_gram130_right : Option (Grid 12) := box19941_11_gram130_rightRows.map Grid.ofRows
private theorem box19941_11_gram130_right_eq : splitChild? row19941Orientation.signs box19941_11_gram130_run0 0 0 3 11 (-159384271114962) true = box19941_11_gram130_right := by decide +kernel

private def box19941_11_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram130_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_11_gram131_run0 : Option (Grid 12) := box19941_11_gram131_run0Rows.map Grid.ofRows
private theorem box19941_11_gram131_run0_eq : (box19941_11_gram130_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_11_gram131_run0 := by decide +kernel

private theorem box19941_11_gram131_run : box19941_11_gram130_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_11_gram131_run0 :=
  box19941_11_gram131_run0_eq

def box19941_11_gram131 : Tree 12 := .close 1 0xb031
private theorem box19941_11_gram131_checked : box19941_11_gram131.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram130_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram131_run (by decide +kernel)

private def box19941_11_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram130_right.bind (run row19941Orientation.signs 1 0x81b3))).map Grid.toRows)
private def box19941_11_gram132_run0 : Option (Grid 12) := box19941_11_gram132_run0Rows.map Grid.ofRows
private theorem box19941_11_gram132_run0_eq : (box19941_11_gram130_right.bind (run row19941Orientation.signs 1 0x81b3)) = box19941_11_gram132_run0 := by decide +kernel

private theorem box19941_11_gram132_run : box19941_11_gram130_right.bind (run row19941Orientation.signs 1 0x81b3) = box19941_11_gram132_run0 :=
  box19941_11_gram132_run0_eq

private def box19941_11_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram132_run0 0 0 4 11 (159384271114961) false).map Grid.toRows)
private def box19941_11_gram132_left : Option (Grid 12) := box19941_11_gram132_leftRows.map Grid.ofRows
private theorem box19941_11_gram132_left_eq : splitChild? row19941Orientation.signs box19941_11_gram132_run0 0 0 4 11 (159384271114961) false = box19941_11_gram132_left := by decide +kernel

private def box19941_11_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram132_run0 0 0 4 11 (159384271114961) true).map Grid.toRows)
private def box19941_11_gram132_right : Option (Grid 12) := box19941_11_gram132_rightRows.map Grid.ofRows
private theorem box19941_11_gram132_right_eq : splitChild? row19941Orientation.signs box19941_11_gram132_run0 0 0 4 11 (159384271114961) true = box19941_11_gram132_right := by decide +kernel

private def box19941_11_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram132_left.bind (run row19941Orientation.signs 11 0xb1a7a1b471b4b7a4b174a174b47174ba71baa1b4b741))).map Grid.toRows)
private def box19941_11_gram133_run0 : Option (Grid 12) := box19941_11_gram133_run0Rows.map Grid.ofRows
private theorem box19941_11_gram133_run0_eq : (box19941_11_gram132_left.bind (run row19941Orientation.signs 11 0xb1a7a1b471b4b7a4b174a174b47174ba71baa1b4b741)) = box19941_11_gram133_run0 := by decide +kernel

private theorem box19941_11_gram133_run : box19941_11_gram132_left.bind (run row19941Orientation.signs 11 0xb1a7a1b471b4b7a4b174a174b47174ba71baa1b4b741) = box19941_11_gram133_run0 :=
  box19941_11_gram133_run0_eq

def box19941_11_gram133 : Tree 12 := .close 11 0xb1a7a1b471b4b7a4b174a174b47174ba71baa1b4b741
private theorem box19941_11_gram133_checked : box19941_11_gram133.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram132_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram133_run (by decide +kernel)

private def box19941_11_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram132_right.bind (run row19941Orientation.signs 15 0x715275b1b7a172517541723174ba71bab1a7a1b4b7a4b78354b1874184b0))).map Grid.toRows)
private def box19941_11_gram134_run0 : Option (Grid 12) := box19941_11_gram134_run0Rows.map Grid.ofRows
private theorem box19941_11_gram134_run0_eq : (box19941_11_gram132_right.bind (run row19941Orientation.signs 15 0x715275b1b7a172517541723174ba71bab1a7a1b4b7a4b78354b1874184b0)) = box19941_11_gram134_run0 := by decide +kernel

private theorem box19941_11_gram134_run : box19941_11_gram132_right.bind (run row19941Orientation.signs 15 0x715275b1b7a172517541723174ba71bab1a7a1b4b7a4b78354b1874184b0) = box19941_11_gram134_run0 :=
  box19941_11_gram134_run0_eq

def box19941_11_gram134 : Tree 12 := .close 15 0x715275b1b7a172517541723174ba71bab1a7a1b4b7a4b78354b1874184b0
private theorem box19941_11_gram134_checked : box19941_11_gram134.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram132_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram134_run (by decide +kernel)

def box19941_11_gram132 : Tree 12 := .split 1 0x81b3 4 11 (159384271114961) box19941_11_gram133 box19941_11_gram134
private theorem box19941_11_gram132_checked : box19941_11_gram132.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram130_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram132_run box19941_11_gram132_left_eq box19941_11_gram132_right_eq box19941_11_gram133_checked box19941_11_gram134_checked

def box19941_11_gram130 : Tree 12 := .split 3 0x74bab051b731 3 11 (-159384271114962) box19941_11_gram131 box19941_11_gram132
private theorem box19941_11_gram130_checked : box19941_11_gram130.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram116_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram130_run box19941_11_gram130_left_eq box19941_11_gram130_right_eq box19941_11_gram131_checked box19941_11_gram132_checked

def box19941_11_gram116 : Tree 12 := .split 0 0x0 1 11 (66143816184664) box19941_11_gram117 box19941_11_gram130
theorem box19941_11_gram116_checked : box19941_11_gram116.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram116_run box19941_11_gram116_left_eq box19941_11_gram116_right_eq box19941_11_gram117_checked box19941_11_gram130_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
