module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram1976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1966_right.bind (run row27686Orientation.signs 6 0x76536372537175a176517031))).map Grid.toRows)
private def box27686_31_gram1976_run0 : Option (Grid 12) := box27686_31_gram1976_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1976_run0_eq : (box27686_31_gram1966_right.bind (run row27686Orientation.signs 6 0x76536372537175a176517031)) = box27686_31_gram1976_run0 := by decide +kernel

private theorem box27686_31_gram1976_run : box27686_31_gram1966_right.bind (run row27686Orientation.signs 6 0x76536372537175a176517031) = box27686_31_gram1976_run0 :=
  box27686_31_gram1976_run0_eq

private def box27686_31_gram1976_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1976_run0 0 0 3 7 (86676767153146) false).map Grid.toRows)
private def box27686_31_gram1976_left : Option (Grid 12) := box27686_31_gram1976_leftRows.map Grid.ofRows
private theorem box27686_31_gram1976_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1976_run0 0 0 3 7 (86676767153146) false = box27686_31_gram1976_left := by decide +kernel

private def box27686_31_gram1976_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1976_run0 0 0 3 7 (86676767153146) true).map Grid.toRows)
private def box27686_31_gram1976_right : Option (Grid 12) := box27686_31_gram1976_rightRows.map Grid.ofRows
private theorem box27686_31_gram1976_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1976_run0 0 0 3 7 (86676767153146) true = box27686_31_gram1976_right := by decide +kernel

private def box27686_31_gram1977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1976_left.bind (run row27686Orientation.signs 8 0x63525273217332706372537170313270))).map Grid.toRows)
private def box27686_31_gram1977_run0 : Option (Grid 12) := box27686_31_gram1977_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1977_run0_eq : (box27686_31_gram1976_left.bind (run row27686Orientation.signs 8 0x63525273217332706372537170313270)) = box27686_31_gram1977_run0 := by decide +kernel

private theorem box27686_31_gram1977_run : box27686_31_gram1976_left.bind (run row27686Orientation.signs 8 0x63525273217332706372537170313270) = box27686_31_gram1977_run0 :=
  box27686_31_gram1977_run0_eq

private def box27686_31_gram1977_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1977_run0 0 0 1 10 (92051113150987) false).map Grid.toRows)
private def box27686_31_gram1977_left : Option (Grid 12) := box27686_31_gram1977_leftRows.map Grid.ofRows
private theorem box27686_31_gram1977_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1977_run0 0 0 1 10 (92051113150987) false = box27686_31_gram1977_left := by decide +kernel

private def box27686_31_gram1977_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1977_run0 0 0 1 10 (92051113150987) true).map Grid.toRows)
private def box27686_31_gram1977_right : Option (Grid 12) := box27686_31_gram1977_rightRows.map Grid.ofRows
private theorem box27686_31_gram1977_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1977_run0 0 0 1 10 (92051113150987) true = box27686_31_gram1977_right := by decide +kernel

private def box27686_31_gram1978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1977_left.bind (run row27686Orientation.signs 30 0x61757621617576216175978387a140517621983061a56175817380735073a653635287a150a1547184a743a752738173a073765387a175a1a471a371))).map Grid.toRows)
private def box27686_31_gram1978_run0 : Option (Grid 12) := box27686_31_gram1978_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1978_run0_eq : (box27686_31_gram1977_left.bind (run row27686Orientation.signs 30 0x61757621617576216175978387a140517621983061a56175817380735073a653635287a150a1547184a743a752738173a073765387a175a1a471a371)) = box27686_31_gram1978_run0 := by decide +kernel

private theorem box27686_31_gram1978_run : box27686_31_gram1977_left.bind (run row27686Orientation.signs 30 0x61757621617576216175978387a140517621983061a56175817380735073a653635287a150a1547184a743a752738173a073765387a175a1a471a371) = box27686_31_gram1978_run0 :=
  box27686_31_gram1978_run0_eq

private def box27686_31_gram1978_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1978_run0 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram1978_left : Option (Grid 12) := box27686_31_gram1978_leftRows.map Grid.ofRows
private theorem box27686_31_gram1978_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1978_run0 0 0 1 7 (-35863253350089) false = box27686_31_gram1978_left := by decide +kernel

private def box27686_31_gram1978_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1978_run0 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram1978_right : Option (Grid 12) := box27686_31_gram1978_rightRows.map Grid.ofRows
private theorem box27686_31_gram1978_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1978_run0 0 0 1 7 (-35863253350089) true = box27686_31_gram1978_right := by decide +kernel

private def box27686_31_gram1979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1978_left.bind (run row27686Orientation.signs 30 0x98b6967597839843954387a184a186715471537143719541762121a096b843a76175a2738173a073914387a175a154a18671a471a371437170317621))).map Grid.toRows)
private def box27686_31_gram1979_run0 : Option (Grid 12) := box27686_31_gram1979_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1979_run0_eq : (box27686_31_gram1978_left.bind (run row27686Orientation.signs 30 0x98b6967597839843954387a184a186715471537143719541762121a096b843a76175a2738173a073914387a175a154a18671a471a371437170317621)) = box27686_31_gram1979_run0 := by decide +kernel

private theorem box27686_31_gram1979_run : box27686_31_gram1978_left.bind (run row27686Orientation.signs 30 0x98b6967597839843954387a184a186715471537143719541762121a096b843a76175a2738173a073914387a175a154a18671a471a371437170317621) = box27686_31_gram1979_run0 :=
  box27686_31_gram1979_run0_eq

def box27686_31_gram1979 : Tree 12 := .close 30 0x98b6967597839843954387a184a186715471537143719541762121a096b843a76175a2738173a073914387a175a154a18671a471a371437170317621
private theorem box27686_31_gram1979_checked : box27686_31_gram1979.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1978_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1979_run (by decide +kernel)

private def box27686_31_gram1980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1978_right.bind (run row27686Orientation.signs 26 0x86b996b898b696718671762121a0984096b8617587a3a27381732173a0738073914387a175a184a18671a471a371437170317621))).map Grid.toRows)
private def box27686_31_gram1980_run0 : Option (Grid 12) := box27686_31_gram1980_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1980_run0_eq : (box27686_31_gram1978_right.bind (run row27686Orientation.signs 26 0x86b996b898b696718671762121a0984096b8617587a3a27381732173a0738073914387a175a184a18671a471a371437170317621)) = box27686_31_gram1980_run0 := by decide +kernel

private theorem box27686_31_gram1980_run : box27686_31_gram1978_right.bind (run row27686Orientation.signs 26 0x86b996b898b696718671762121a0984096b8617587a3a27381732173a0738073914387a175a184a18671a471a371437170317621) = box27686_31_gram1980_run0 :=
  box27686_31_gram1980_run0_eq

def box27686_31_gram1980 : Tree 12 := .close 26 0x86b996b898b696718671762121a0984096b8617587a3a27381732173a0738073914387a175a184a18671a471a371437170317621
private theorem box27686_31_gram1980_checked : box27686_31_gram1980.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1978_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1980_run (by decide +kernel)

def box27686_31_gram1978 : Tree 12 := .split 30 0x61757621617576216175978387a140517621983061a56175817380735073a653635287a150a1547184a743a752738173a073765387a175a1a471a371 1 7 (-35863253350089) box27686_31_gram1979 box27686_31_gram1980
private theorem box27686_31_gram1978_checked : box27686_31_gram1978.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1977_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1978_run box27686_31_gram1978_left_eq box27686_31_gram1978_right_eq box27686_31_gram1979_checked box27686_31_gram1980_checked

private def box27686_31_gram1981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1977_right.bind (run row27686Orientation.signs 32 0x96b8617586717621617576219840617597838173807387a184a176216175817387a1762198406175817387a184a17621617576216175817387a1762184a061758173807387a14051954150317621617581735073914387a1847154715371762143a761a58173a073a653765387a175a1a471a371))).map Grid.toRows)
private def box27686_31_gram1981_run0 : Option (Grid 12) := box27686_31_gram1981_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1981_run0_eq : (box27686_31_gram1977_right.bind (run row27686Orientation.signs 32 0x96b8617586717621617576219840617597838173807387a184a176216175817387a1762198406175817387a184a17621617576216175817387a1762184a061758173807387a14051954150317621617581735073914387a1847154715371762143a761a58173a073a653765387a175a1a471a371)) = box27686_31_gram1981_run0 := by decide +kernel

private def box27686_31_gram1981_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1981_run0.bind (run row27686Orientation.signs 26 0x96b8617586717621617576219840617597838173807387a184a176216175817387a1762198406175817387a184a1762161757621))).map Grid.toRows)
private def box27686_31_gram1981_run32 : Option (Grid 12) := box27686_31_gram1981_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1981_run32_eq : (box27686_31_gram1981_run0.bind (run row27686Orientation.signs 26 0x96b8617586717621617576219840617597838173807387a184a176216175817387a1762198406175817387a184a1762161757621)) = box27686_31_gram1981_run32 := by decide +kernel

private theorem box27686_31_gram1981_run : box27686_31_gram1977_right.bind (run row27686Orientation.signs 58 0x96b8617586717621617576219840617597838173807387a184a176216175817387a1762198406175817387a184a17621617576216175817387a1762184a061758173807387a14051954150317621617581735073914387a1847154715371762143a761a58173a073a653765387a175a1a471a371) = box27686_31_gram1981_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x96b8617586717621617576219840617597838173807387a184a176216175817387a1762198406175817387a184a17621617576216175817387a1762184a061758173807387a14051954150317621617581735073914387a1847154715371762143a761a58173a073a653765387a175a1a471a371 box27686_31_gram1981_run0_eq (box27686_31_gram1981_run32_eq)

private def box27686_31_gram1981_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1981_run32 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram1981_left : Option (Grid 12) := box27686_31_gram1981_leftRows.map Grid.ofRows
private theorem box27686_31_gram1981_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1981_run32 0 0 1 7 (-35863253350089) false = box27686_31_gram1981_left := by decide +kernel

private def box27686_31_gram1981_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1981_run32 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram1981_right : Option (Grid 12) := box27686_31_gram1981_rightRows.map Grid.ofRows
private theorem box27686_31_gram1981_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1981_run32 0 0 1 7 (-35863253350089) true = box27686_31_gram1981_right := by decide +kernel

private def box27686_31_gram1982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1981_left.bind (run row27686Orientation.signs 16 0x98b696759843954384a18671547153714371762143a76175217387a175a1a471))).map Grid.toRows)
private def box27686_31_gram1982_run0 : Option (Grid 12) := box27686_31_gram1982_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1982_run0_eq : (box27686_31_gram1981_left.bind (run row27686Orientation.signs 16 0x98b696759843954384a18671547153714371762143a76175217387a175a1a471)) = box27686_31_gram1982_run0 := by decide +kernel

private theorem box27686_31_gram1982_run : box27686_31_gram1981_left.bind (run row27686Orientation.signs 16 0x98b696759843954384a18671547153714371762143a76175217387a175a1a471) = box27686_31_gram1982_run0 :=
  box27686_31_gram1982_run0_eq

def box27686_31_gram1982 : Tree 12 := .close 16 0x98b696759843954384a18671547153714371762143a76175217387a175a1a471
private theorem box27686_31_gram1982_checked : box27686_31_gram1982.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1981_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1982_run (by decide +kernel)

private def box27686_31_gram1983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1981_right.bind (run row27686Orientation.signs 32 0xa09898b69675a97497838073975387a1867153719541762121a0984086b996b898b69675617587a3a27381732173a073807397539543914387a175a184a18671a4715471a3715371437170317621))).map Grid.toRows)
private def box27686_31_gram1983_run0 : Option (Grid 12) := box27686_31_gram1983_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1983_run0_eq : (box27686_31_gram1981_right.bind (run row27686Orientation.signs 32 0xa09898b69675a97497838073975387a1867153719541762121a0984086b996b898b69675617587a3a27381732173a073807397539543914387a175a184a18671a4715471a3715371437170317621)) = box27686_31_gram1983_run0 := by decide +kernel

private def box27686_31_gram1983_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1983_run0.bind (run row27686Orientation.signs 7 0xa09898b69675a974978380739753))).map Grid.toRows)
private def box27686_31_gram1983_run32 : Option (Grid 12) := box27686_31_gram1983_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1983_run32_eq : (box27686_31_gram1983_run0.bind (run row27686Orientation.signs 7 0xa09898b69675a974978380739753)) = box27686_31_gram1983_run32 := by decide +kernel

private theorem box27686_31_gram1983_run : box27686_31_gram1981_right.bind (run row27686Orientation.signs 39 0xa09898b69675a97497838073975387a1867153719541762121a0984086b996b898b69675617587a3a27381732173a073807397539543914387a175a184a18671a4715471a3715371437170317621) = box27686_31_gram1983_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xa09898b69675a97497838073975387a1867153719541762121a0984086b996b898b69675617587a3a27381732173a073807397539543914387a175a184a18671a4715471a3715371437170317621 box27686_31_gram1983_run0_eq (box27686_31_gram1983_run32_eq)

def box27686_31_gram1983 : Tree 12 := .close 39 0xa09898b69675a97497838073975387a1867153719541762121a0984086b996b898b69675617587a3a27381732173a073807397539543914387a175a184a18671a4715471a3715371437170317621
private theorem box27686_31_gram1983_checked : box27686_31_gram1983.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1981_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1983_run (by decide +kernel)

def box27686_31_gram1981 : Tree 12 := .split 58 0x96b8617586717621617576219840617597838173807387a184a176216175817387a1762198406175817387a184a17621617576216175817387a1762184a061758173807387a14051954150317621617581735073914387a1847154715371762143a761a58173a073a653765387a175a1a471a371 1 7 (-35863253350089) box27686_31_gram1982 box27686_31_gram1983
private theorem box27686_31_gram1981_checked : box27686_31_gram1981.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1977_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1981_run box27686_31_gram1981_left_eq box27686_31_gram1981_right_eq box27686_31_gram1982_checked box27686_31_gram1983_checked

def box27686_31_gram1977 : Tree 12 := .split 8 0x63525273217332706372537170313270 1 10 (92051113150987) box27686_31_gram1978 box27686_31_gram1981
private theorem box27686_31_gram1977_checked : box27686_31_gram1977.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1976_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1977_run box27686_31_gram1977_left_eq box27686_31_gram1977_right_eq box27686_31_gram1978_checked box27686_31_gram1981_checked

private def box27686_31_gram1984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1976_right.bind (run row27686Orientation.signs 8 0x21736372327076536372537170313270))).map Grid.toRows)
private def box27686_31_gram1984_run0 : Option (Grid 12) := box27686_31_gram1984_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1984_run0_eq : (box27686_31_gram1976_right.bind (run row27686Orientation.signs 8 0x21736372327076536372537170313270)) = box27686_31_gram1984_run0 := by decide +kernel

private theorem box27686_31_gram1984_run : box27686_31_gram1976_right.bind (run row27686Orientation.signs 8 0x21736372327076536372537170313270) = box27686_31_gram1984_run0 :=
  box27686_31_gram1984_run0_eq

private def box27686_31_gram1984_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1984_run0 0 0 1 10 (92051113150987) false).map Grid.toRows)
private def box27686_31_gram1984_left : Option (Grid 12) := box27686_31_gram1984_leftRows.map Grid.ofRows
private theorem box27686_31_gram1984_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1984_run0 0 0 1 10 (92051113150987) false = box27686_31_gram1984_left := by decide +kernel

private def box27686_31_gram1984_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1984_run0 0 0 1 10 (92051113150987) true).map Grid.toRows)
private def box27686_31_gram1984_right : Option (Grid 12) := box27686_31_gram1984_rightRows.map Grid.ofRows
private theorem box27686_31_gram1984_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1984_run0 0 0 1 10 (92051113150987) true = box27686_31_gram1984_right := by decide +kernel

private def box27686_31_gram1985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1984_left.bind (run row27686Orientation.signs 25 0x6175762161757621617597837621983061a561758073a653635287a153714051527381735073765387a175a154a1a471a371))).map Grid.toRows)
private def box27686_31_gram1985_run0 : Option (Grid 12) := box27686_31_gram1985_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1985_run0_eq : (box27686_31_gram1984_left.bind (run row27686Orientation.signs 25 0x6175762161757621617597837621983061a561758073a653635287a153714051527381735073765387a175a154a1a471a371)) = box27686_31_gram1985_run0 := by decide +kernel

private theorem box27686_31_gram1985_run : box27686_31_gram1984_left.bind (run row27686Orientation.signs 25 0x6175762161757621617597837621983061a561758073a653635287a153714051527381735073765387a175a154a1a471a371) = box27686_31_gram1985_run0 :=
  box27686_31_gram1985_run0_eq

private def box27686_31_gram1985_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1985_run0 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram1985_left : Option (Grid 12) := box27686_31_gram1985_leftRows.map Grid.ofRows
private theorem box27686_31_gram1985_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1985_run0 0 0 1 7 (-35863253350089) false = box27686_31_gram1985_left := by decide +kernel

private def box27686_31_gram1985_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1985_run0 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram1985_right : Option (Grid 12) := box27686_31_gram1985_rightRows.map Grid.ofRows
private theorem box27686_31_gram1985_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1985_run0 0 0 1 7 (-35863253350089) true = box27686_31_gram1985_right := by decide +kernel

private def box27686_31_gram1986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1985_left.bind (run row27686Orientation.signs 32 0x409898b6967597838073984395438671547153714371405195415031762184a021a096b843a7617587a3a2738173a073807375a154a18671a471a371537170317621))).map Grid.toRows)
private def box27686_31_gram1986_run0 : Option (Grid 12) := box27686_31_gram1986_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1986_run0_eq : (box27686_31_gram1985_left.bind (run row27686Orientation.signs 32 0x409898b6967597838073984395438671547153714371405195415031762184a021a096b843a7617587a3a2738173a073807375a154a18671a471a371537170317621)) = box27686_31_gram1986_run0 := by decide +kernel

private def box27686_31_gram1986_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1986_run0.bind (run row27686Orientation.signs 1 0x4098))).map Grid.toRows)
private def box27686_31_gram1986_run32 : Option (Grid 12) := box27686_31_gram1986_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1986_run32_eq : (box27686_31_gram1986_run0.bind (run row27686Orientation.signs 1 0x4098)) = box27686_31_gram1986_run32 := by decide +kernel

private theorem box27686_31_gram1986_run : box27686_31_gram1985_left.bind (run row27686Orientation.signs 33 0x409898b6967597838073984395438671547153714371405195415031762184a021a096b843a7617587a3a2738173a073807375a154a18671a471a371537170317621) = box27686_31_gram1986_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x409898b6967597838073984395438671547153714371405195415031762184a021a096b843a7617587a3a2738173a073807375a154a18671a471a371537170317621 box27686_31_gram1986_run0_eq (box27686_31_gram1986_run32_eq)

def box27686_31_gram1986 : Tree 12 := .close 33 0x409898b6967597838073984395438671547153714371405195415031762184a021a096b843a7617587a3a2738173a073807375a154a18671a471a371537170317621
private theorem box27686_31_gram1986_checked : box27686_31_gram1986.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1985_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1986_run (by decide +kernel)

private def box27686_31_gram1987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1985_right.bind (run row27686Orientation.signs 23 0x86b996b898b696718671762121a0983096b8617587a3a27381732173a0738073914375a18671a371437170317621))).map Grid.toRows)
private def box27686_31_gram1987_run0 : Option (Grid 12) := box27686_31_gram1987_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1987_run0_eq : (box27686_31_gram1985_right.bind (run row27686Orientation.signs 23 0x86b996b898b696718671762121a0983096b8617587a3a27381732173a0738073914375a18671a371437170317621)) = box27686_31_gram1987_run0 := by decide +kernel

private theorem box27686_31_gram1987_run : box27686_31_gram1985_right.bind (run row27686Orientation.signs 23 0x86b996b898b696718671762121a0983096b8617587a3a27381732173a0738073914375a18671a371437170317621) = box27686_31_gram1987_run0 :=
  box27686_31_gram1987_run0_eq

def box27686_31_gram1987 : Tree 12 := .close 23 0x86b996b898b696718671762121a0983096b8617587a3a27381732173a0738073914375a18671a371437170317621
private theorem box27686_31_gram1987_checked : box27686_31_gram1987.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1985_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1987_run (by decide +kernel)

def box27686_31_gram1985 : Tree 12 := .split 25 0x6175762161757621617597837621983061a561758073a653635287a153714051527381735073765387a175a154a1a471a371 1 7 (-35863253350089) box27686_31_gram1986 box27686_31_gram1987
private theorem box27686_31_gram1985_checked : box27686_31_gram1985.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1984_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1985_run box27686_31_gram1985_left_eq box27686_31_gram1985_right_eq box27686_31_gram1986_checked box27686_31_gram1987_checked

private def box27686_31_gram1988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1984_right.bind (run row27686Orientation.signs 32 0x96b861758671762198306175807387a1762161759783817387a1762161757621983061a5a653765391436352405143a7527381738073507387a175a154a1a471a371))).map Grid.toRows)
private def box27686_31_gram1988_run0 : Option (Grid 12) := box27686_31_gram1988_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1988_run0_eq : (box27686_31_gram1984_right.bind (run row27686Orientation.signs 32 0x96b861758671762198306175807387a1762161759783817387a1762161757621983061a5a653765391436352405143a7527381738073507387a175a154a1a471a371)) = box27686_31_gram1988_run0 := by decide +kernel

private def box27686_31_gram1988_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1988_run0.bind (run row27686Orientation.signs 1 0x96b8))).map Grid.toRows)
private def box27686_31_gram1988_run32 : Option (Grid 12) := box27686_31_gram1988_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1988_run32_eq : (box27686_31_gram1988_run0.bind (run row27686Orientation.signs 1 0x96b8)) = box27686_31_gram1988_run32 := by decide +kernel

private theorem box27686_31_gram1988_run : box27686_31_gram1984_right.bind (run row27686Orientation.signs 33 0x96b861758671762198306175807387a1762161759783817387a1762161757621983061a5a653765391436352405143a7527381738073507387a175a154a1a471a371) = box27686_31_gram1988_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x96b861758671762198306175807387a1762161759783817387a1762161757621983061a5a653765391436352405143a7527381738073507387a175a154a1a471a371 box27686_31_gram1988_run0_eq (box27686_31_gram1988_run32_eq)

private def box27686_31_gram1988_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1988_run32 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram1988_left : Option (Grid 12) := box27686_31_gram1988_leftRows.map Grid.ofRows
private theorem box27686_31_gram1988_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1988_run32 0 0 1 7 (-35863253350089) false = box27686_31_gram1988_left := by decide +kernel

private def box27686_31_gram1988_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1988_run32 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram1988_right : Option (Grid 12) := box27686_31_gram1988_rightRows.map Grid.ofRows
private theorem box27686_31_gram1988_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1988_run32 0 0 1 7 (-35863253350089) true = box27686_31_gram1988_right := by decide +kernel

private def box27686_31_gram1989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1988_left.bind (run row27686Orientation.signs 25 0x98b6967598a397839753954386715471537143719541762121a0a94096b843a7617587a3a273a07375a18671a471a3717031))).map Grid.toRows)
private def box27686_31_gram1989_run0 : Option (Grid 12) := box27686_31_gram1989_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1989_run0_eq : (box27686_31_gram1988_left.bind (run row27686Orientation.signs 25 0x98b6967598a397839753954386715471537143719541762121a0a94096b843a7617587a3a273a07375a18671a471a3717031)) = box27686_31_gram1989_run0 := by decide +kernel

private theorem box27686_31_gram1989_run : box27686_31_gram1988_left.bind (run row27686Orientation.signs 25 0x98b6967598a397839753954386715471537143719541762121a0a94096b843a7617587a3a273a07375a18671a471a3717031) = box27686_31_gram1989_run0 :=
  box27686_31_gram1989_run0_eq

def box27686_31_gram1989 : Tree 12 := .close 25 0x98b6967598a397839753954386715471537143719541762121a0a94096b843a7617587a3a273a07375a18671a471a3717031
private theorem box27686_31_gram1989_checked : box27686_31_gram1989.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1988_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1989_run (by decide +kernel)

private def box27686_31_gram1990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1988_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759783867153719541762121a0983096b898b6617587a3a27381732173a0738073914387a175a1967186715471a3714371973170317621))).map Grid.toRows)
private def box27686_31_gram1990_run0 : Option (Grid 12) := box27686_31_gram1990_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1990_run0_eq : (box27686_31_gram1988_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759783867153719541762121a0983096b898b6617587a3a27381732173a0738073914387a175a1967186715471a3714371973170317621)) = box27686_31_gram1990_run0 := by decide +kernel

private def box27686_31_gram1990_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1990_run0.bind (run row27686Orientation.signs 1 0x63b9))).map Grid.toRows)
private def box27686_31_gram1990_run32 : Option (Grid 12) := box27686_31_gram1990_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1990_run32_eq : (box27686_31_gram1990_run0.bind (run row27686Orientation.signs 1 0x63b9)) = box27686_31_gram1990_run32 := by decide +kernel

private theorem box27686_31_gram1990_run : box27686_31_gram1988_right.bind (run row27686Orientation.signs 33 0x63b996b8b39898b6967563759783867153719541762121a0983096b898b6617587a3a27381732173a0738073914387a175a1967186715471a3714371973170317621) = box27686_31_gram1990_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x63b996b8b39898b6967563759783867153719541762121a0983096b898b6617587a3a27381732173a0738073914387a175a1967186715471a3714371973170317621 box27686_31_gram1990_run0_eq (box27686_31_gram1990_run32_eq)

def box27686_31_gram1990 : Tree 12 := .close 33 0x63b996b8b39898b6967563759783867153719541762121a0983096b898b6617587a3a27381732173a0738073914387a175a1967186715471a3714371973170317621
private theorem box27686_31_gram1990_checked : box27686_31_gram1990.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1988_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1990_run (by decide +kernel)

def box27686_31_gram1988 : Tree 12 := .split 33 0x96b861758671762198306175807387a1762161759783817387a1762161757621983061a5a653765391436352405143a7527381738073507387a175a154a1a471a371 1 7 (-35863253350089) box27686_31_gram1989 box27686_31_gram1990
private theorem box27686_31_gram1988_checked : box27686_31_gram1988.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1984_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1988_run box27686_31_gram1988_left_eq box27686_31_gram1988_right_eq box27686_31_gram1989_checked box27686_31_gram1990_checked

def box27686_31_gram1984 : Tree 12 := .split 8 0x21736372327076536372537170313270 1 10 (92051113150987) box27686_31_gram1985 box27686_31_gram1988
private theorem box27686_31_gram1984_checked : box27686_31_gram1984.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1976_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1984_run box27686_31_gram1984_left_eq box27686_31_gram1984_right_eq box27686_31_gram1985_checked box27686_31_gram1988_checked

def box27686_31_gram1976 : Tree 12 := .split 6 0x76536372537175a176517031 3 7 (86676767153146) box27686_31_gram1977 box27686_31_gram1984
theorem box27686_31_gram1976_checked : box27686_31_gram1976.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1966_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1976_run box27686_31_gram1976_left_eq box27686_31_gram1976_right_eq box27686_31_gram1977_checked box27686_31_gram1984_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
