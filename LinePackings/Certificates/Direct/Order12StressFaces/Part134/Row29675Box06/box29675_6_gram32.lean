module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box06.Bounds

/-! # Gram checks for row 29675 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29675_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram4_right.bind (run row29675Orientation.signs 1 0x8740))).map Grid.toRows)
private def box29675_6_gram32_run0 : Option (Grid 12) := box29675_6_gram32_run0Rows.map Grid.ofRows
private theorem box29675_6_gram32_run0_eq : (box29675_6_gram4_right.bind (run row29675Orientation.signs 1 0x8740)) = box29675_6_gram32_run0 := by decide +kernel

private theorem box29675_6_gram32_run : box29675_6_gram4_right.bind (run row29675Orientation.signs 1 0x8740) = box29675_6_gram32_run0 :=
  box29675_6_gram32_run0_eq

private def box29675_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram32_run0 0 0 1 8 (-66641564686245) false).map Grid.toRows)
private def box29675_6_gram32_left : Option (Grid 12) := box29675_6_gram32_leftRows.map Grid.ofRows
private theorem box29675_6_gram32_left_eq : splitChild? row29675Orientation.signs box29675_6_gram32_run0 0 0 1 8 (-66641564686245) false = box29675_6_gram32_left := by decide +kernel

private def box29675_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram32_run0 0 0 1 8 (-66641564686245) true).map Grid.toRows)
private def box29675_6_gram32_right : Option (Grid 12) := box29675_6_gram32_rightRows.map Grid.ofRows
private theorem box29675_6_gram32_right_eq : splitChild? row29675Orientation.signs box29675_6_gram32_run0 0 0 1 8 (-66641564686245) true = box29675_6_gram32_right := by decide +kernel

private def box29675_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram32_left.bind (run row29675Orientation.signs 6 0xa541a1747184b89154819081))).map Grid.toRows)
private def box29675_6_gram33_run0 : Option (Grid 12) := box29675_6_gram33_run0Rows.map Grid.ofRows
private theorem box29675_6_gram33_run0_eq : (box29675_6_gram32_left.bind (run row29675Orientation.signs 6 0xa541a1747184b89154819081)) = box29675_6_gram33_run0 := by decide +kernel

private theorem box29675_6_gram33_run : box29675_6_gram32_left.bind (run row29675Orientation.signs 6 0xa541a1747184b89154819081) = box29675_6_gram33_run0 :=
  box29675_6_gram33_run0_eq

private def box29675_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram33_run0 0 0 0 8 (160681018891471) false).map Grid.toRows)
private def box29675_6_gram33_left : Option (Grid 12) := box29675_6_gram33_leftRows.map Grid.ofRows
private theorem box29675_6_gram33_left_eq : splitChild? row29675Orientation.signs box29675_6_gram33_run0 0 0 0 8 (160681018891471) false = box29675_6_gram33_left := by decide +kernel

private def box29675_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram33_run0 0 0 0 8 (160681018891471) true).map Grid.toRows)
private def box29675_6_gram33_right : Option (Grid 12) := box29675_6_gram33_rightRows.map Grid.ofRows
private theorem box29675_6_gram33_right_eq : splitChild? row29675Orientation.signs box29675_6_gram33_run0 0 0 0 8 (160681018891471) true = box29675_6_gram33_right := by decide +kernel

private theorem box29675_6_gram34_run : box29675_6_gram33_left.bind (run row29675Orientation.signs 0 0x0) = box29675_6_gram33_left :=
  run_from_zero row29675Orientation.signs 0 box29675_6_gram33_left

private def box29675_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram33_left 0 0 1 8 (-89930292986378) false).map Grid.toRows)
private def box29675_6_gram34_left : Option (Grid 12) := box29675_6_gram34_leftRows.map Grid.ofRows
private theorem box29675_6_gram34_left_eq : splitChild? row29675Orientation.signs box29675_6_gram33_left 0 0 1 8 (-89930292986378) false = box29675_6_gram34_left := by decide +kernel

private def box29675_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram33_left 0 0 1 8 (-89930292986378) true).map Grid.toRows)
private def box29675_6_gram34_right : Option (Grid 12) := box29675_6_gram34_rightRows.map Grid.ofRows
private theorem box29675_6_gram34_right_eq : splitChild? row29675Orientation.signs box29675_6_gram33_left 0 0 1 8 (-89930292986378) true = box29675_6_gram34_right := by decide +kernel

private def box29675_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram34_left.bind (run row29675Orientation.signs 32 0x50a7a5b6a0b5b075b094758465839083a532b781548150814081b8515341504180314031b7a0b4a0b4503250ba40a54075408130831063a8b7a6b485b094758463827681548143815081b851a841803140314350a150ba40a5408130a8108310b485b185b09471846183b8915481438190815081803161808310))).map Grid.toRows)
private def box29675_6_gram35_run0 : Option (Grid 12) := box29675_6_gram35_run0Rows.map Grid.ofRows
private theorem box29675_6_gram35_run0_eq : (box29675_6_gram34_left.bind (run row29675Orientation.signs 32 0x50a7a5b6a0b5b075b094758465839083a532b781548150814081b8515341504180314031b7a0b4a0b4503250ba40a54075408130831063a8b7a6b485b094758463827681548143815081b851a841803140314350a150ba40a5408130a8108310b485b185b09471846183b8915481438190815081803161808310)) = box29675_6_gram35_run0 := by decide +kernel

private def box29675_6_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram35_run0.bind (run row29675Orientation.signs 29 0x50a7a5b6a0b5b075b094758465839083a532b781548150814081b8515341504180314031b7a0b4a0b4503250ba40a54075408130831063a8b7a6))).map Grid.toRows)
private def box29675_6_gram35_run32 : Option (Grid 12) := box29675_6_gram35_run32Rows.map Grid.ofRows
private theorem box29675_6_gram35_run32_eq : (box29675_6_gram35_run0.bind (run row29675Orientation.signs 29 0x50a7a5b6a0b5b075b094758465839083a532b781548150814081b8515341504180314031b7a0b4a0b4503250ba40a54075408130831063a8b7a6)) = box29675_6_gram35_run32 := by decide +kernel

private theorem box29675_6_gram35_run : box29675_6_gram34_left.bind (run row29675Orientation.signs 61 0x50a7a5b6a0b5b075b094758465839083a532b781548150814081b8515341504180314031b7a0b4a0b4503250ba40a54075408130831063a8b7a6b485b094758463827681548143815081b851a841803140314350a150ba40a5408130a8108310b485b185b09471846183b8915481438190815081803161808310) = box29675_6_gram35_run32 :=
  run_from_eq row29675Orientation.signs 32 29 0x50a7a5b6a0b5b075b094758465839083a532b781548150814081b8515341504180314031b7a0b4a0b4503250ba40a54075408130831063a8b7a6b485b094758463827681548143815081b851a841803140314350a150ba40a5408130a8108310b485b185b09471846183b8915481438190815081803161808310 box29675_6_gram35_run0_eq (box29675_6_gram35_run32_eq)

def box29675_6_gram35 : Tree 12 := .close 61 0x50a7a5b6a0b5b075b094758465839083a532b781548150814081b8515341504180314031b7a0b4a0b4503250ba40a54075408130831063a8b7a6b485b094758463827681548143815081b851a841803140314350a150ba40a5408130a8108310b485b185b09471846183b8915481438190815081803161808310
private theorem box29675_6_gram35_checked : box29675_6_gram35.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram34_left = true :=
  Tree.checkToFrom_close_eq box29675_6_gram35_run (by decide +kernel)

private def box29675_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram34_right.bind (run row29675Orientation.signs 2 0x95415481))).map Grid.toRows)
private def box29675_6_gram36_run0 : Option (Grid 12) := box29675_6_gram36_run0Rows.map Grid.ofRows
private theorem box29675_6_gram36_run0_eq : (box29675_6_gram34_right.bind (run row29675Orientation.signs 2 0x95415481)) = box29675_6_gram36_run0 := by decide +kernel

private theorem box29675_6_gram36_run : box29675_6_gram34_right.bind (run row29675Orientation.signs 2 0x95415481) = box29675_6_gram36_run0 :=
  box29675_6_gram36_run0_eq

private def box29675_6_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram36_run0 0 0 0 8 (137987653623371) false).map Grid.toRows)
private def box29675_6_gram36_left : Option (Grid 12) := box29675_6_gram36_leftRows.map Grid.ofRows
private theorem box29675_6_gram36_left_eq : splitChild? row29675Orientation.signs box29675_6_gram36_run0 0 0 0 8 (137987653623371) false = box29675_6_gram36_left := by decide +kernel

private def box29675_6_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram36_run0 0 0 0 8 (137987653623371) true).map Grid.toRows)
private def box29675_6_gram36_right : Option (Grid 12) := box29675_6_gram36_rightRows.map Grid.ofRows
private theorem box29675_6_gram36_right_eq : splitChild? row29675Orientation.signs box29675_6_gram36_run0 0 0 0 8 (137987653623371) true = box29675_6_gram36_right := by decide +kernel

private def box29675_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram36_left.bind (run row29675Orientation.signs 1 0x6082))).map Grid.toRows)
private def box29675_6_gram37_run0 : Option (Grid 12) := box29675_6_gram37_run0Rows.map Grid.ofRows
private theorem box29675_6_gram37_run0_eq : (box29675_6_gram36_left.bind (run row29675Orientation.signs 1 0x6082)) = box29675_6_gram37_run0 := by decide +kernel

private theorem box29675_6_gram37_run : box29675_6_gram36_left.bind (run row29675Orientation.signs 1 0x6082) = box29675_6_gram37_run0 :=
  box29675_6_gram37_run0_eq

private def box29675_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram37_run0 0 0 1 8 (-78285928836312) false).map Grid.toRows)
private def box29675_6_gram37_left : Option (Grid 12) := box29675_6_gram37_leftRows.map Grid.ofRows
private theorem box29675_6_gram37_left_eq : splitChild? row29675Orientation.signs box29675_6_gram37_run0 0 0 1 8 (-78285928836312) false = box29675_6_gram37_left := by decide +kernel

private def box29675_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram37_run0 0 0 1 8 (-78285928836312) true).map Grid.toRows)
private def box29675_6_gram37_right : Option (Grid 12) := box29675_6_gram37_rightRows.map Grid.ofRows
private theorem box29675_6_gram37_right_eq : splitChild? row29675Orientation.signs box29675_6_gram37_run0 0 0 1 8 (-78285928836312) true = box29675_6_gram37_right := by decide +kernel

private def box29675_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram37_left.bind (run row29675Orientation.signs 9 0xa8414350a150a540b485b185548190815081))).map Grid.toRows)
private def box29675_6_gram38_run0 : Option (Grid 12) := box29675_6_gram38_run0Rows.map Grid.ofRows
private theorem box29675_6_gram38_run0_eq : (box29675_6_gram37_left.bind (run row29675Orientation.signs 9 0xa8414350a150a540b485b185548190815081)) = box29675_6_gram38_run0 := by decide +kernel

private theorem box29675_6_gram38_run : box29675_6_gram37_left.bind (run row29675Orientation.signs 9 0xa8414350a150a540b485b185548190815081) = box29675_6_gram38_run0 :=
  box29675_6_gram38_run0_eq

private def box29675_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram38_run0 0 0 0 8 (126640970989321) false).map Grid.toRows)
private def box29675_6_gram38_left : Option (Grid 12) := box29675_6_gram38_leftRows.map Grid.ofRows
private theorem box29675_6_gram38_left_eq : splitChild? row29675Orientation.signs box29675_6_gram38_run0 0 0 0 8 (126640970989321) false = box29675_6_gram38_left := by decide +kernel

private def box29675_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram38_run0 0 0 0 8 (126640970989321) true).map Grid.toRows)
private def box29675_6_gram38_right : Option (Grid 12) := box29675_6_gram38_rightRows.map Grid.ofRows
private theorem box29675_6_gram38_right_eq : splitChild? row29675Orientation.signs box29675_6_gram38_run0 0 0 0 8 (126640970989321) true = box29675_6_gram38_right := by decide +kernel

private def box29675_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram38_left.bind (run row29675Orientation.signs 9 0xb7a6ba4076808740b0944031608243818310))).map Grid.toRows)
private def box29675_6_gram39_run0 : Option (Grid 12) := box29675_6_gram39_run0Rows.map Grid.ofRows
private theorem box29675_6_gram39_run0_eq : (box29675_6_gram38_left.bind (run row29675Orientation.signs 9 0xb7a6ba4076808740b0944031608243818310)) = box29675_6_gram39_run0 := by decide +kernel

private theorem box29675_6_gram39_run : box29675_6_gram38_left.bind (run row29675Orientation.signs 9 0xb7a6ba4076808740b0944031608243818310) = box29675_6_gram39_run0 :=
  box29675_6_gram39_run0_eq

private def box29675_6_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram39_run0 0 0 1 8 (-84108110911345) false).map Grid.toRows)
private def box29675_6_gram39_left : Option (Grid 12) := box29675_6_gram39_leftRows.map Grid.ofRows
private theorem box29675_6_gram39_left_eq : splitChild? row29675Orientation.signs box29675_6_gram39_run0 0 0 1 8 (-84108110911345) false = box29675_6_gram39_left := by decide +kernel

private def box29675_6_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram39_run0 0 0 1 8 (-84108110911345) true).map Grid.toRows)
private def box29675_6_gram39_right : Option (Grid 12) := box29675_6_gram39_rightRows.map Grid.ofRows
private theorem box29675_6_gram39_right_eq : splitChild? row29675Orientation.signs box29675_6_gram39_run0 0 0 1 8 (-84108110911345) true = box29675_6_gram39_right := by decide +kernel

private def box29675_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram39_left.bind (run row29675Orientation.signs 31 0xb75275b0b7a0b750b250b075b0945283b781b851534150414031b7a0ba407540b485b185b09475847184b152b89194815481438190815081328021808310))).map Grid.toRows)
private def box29675_6_gram40_run0 : Option (Grid 12) := box29675_6_gram40_run0Rows.map Grid.ofRows
private theorem box29675_6_gram40_run0_eq : (box29675_6_gram39_left.bind (run row29675Orientation.signs 31 0xb75275b0b7a0b750b250b075b0945283b781b851534150414031b7a0ba407540b485b185b09475847184b152b89194815481438190815081328021808310)) = box29675_6_gram40_run0 := by decide +kernel

private theorem box29675_6_gram40_run : box29675_6_gram39_left.bind (run row29675Orientation.signs 31 0xb75275b0b7a0b750b250b075b0945283b781b851534150414031b7a0ba407540b485b185b09475847184b152b89194815481438190815081328021808310) = box29675_6_gram40_run0 :=
  box29675_6_gram40_run0_eq

def box29675_6_gram40 : Tree 12 := .close 31 0xb75275b0b7a0b750b250b075b0945283b781b851534150414031b7a0ba407540b485b185b09475847184b152b89194815481438190815081328021808310
private theorem box29675_6_gram40_checked : box29675_6_gram40.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram39_left = true :=
  Tree.checkToFrom_close_eq box29675_6_gram40_run (by decide +kernel)

private def box29675_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram39_right.bind (run row29675Orientation.signs 10 0xba40a470b0944031b48575849481548143815081))).map Grid.toRows)
private def box29675_6_gram41_run0 : Option (Grid 12) := box29675_6_gram41_run0Rows.map Grid.ofRows
private theorem box29675_6_gram41_run0_eq : (box29675_6_gram39_right.bind (run row29675Orientation.signs 10 0xba40a470b0944031b48575849481548143815081)) = box29675_6_gram41_run0 := by decide +kernel

private theorem box29675_6_gram41_run : box29675_6_gram39_right.bind (run row29675Orientation.signs 10 0xba40a470b0944031b48575849481548143815081) = box29675_6_gram41_run0 :=
  box29675_6_gram41_run0_eq

private def box29675_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram41_run0 0 0 0 8 (120967629672296) false).map Grid.toRows)
private def box29675_6_gram41_left : Option (Grid 12) := box29675_6_gram41_leftRows.map Grid.ofRows
private theorem box29675_6_gram41_left_eq : splitChild? row29675Orientation.signs box29675_6_gram41_run0 0 0 0 8 (120967629672296) false = box29675_6_gram41_left := by decide +kernel

private def box29675_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram41_run0 0 0 0 8 (120967629672296) true).map Grid.toRows)
private def box29675_6_gram41_right : Option (Grid 12) := box29675_6_gram41_rightRows.map Grid.ofRows
private theorem box29675_6_gram41_right_eq : splitChild? row29675Orientation.signs box29675_6_gram41_run0 0 0 0 8 (120967629672296) true = box29675_6_gram41_right := by decide +kernel

private def box29675_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram41_left.bind (run row29675Orientation.signs 32 0x20b5b2a5b0a5ba85a275b075a07550a45074a85475a3a853a253735275a0a470a450a840a540a5b6b7a673a565727352b8915341403175a07680a4507540a5b6708260826572653243817680328087408310))).map Grid.toRows)
private def box29675_6_gram42_run0 : Option (Grid 12) := box29675_6_gram42_run0Rows.map Grid.ofRows
private theorem box29675_6_gram42_run0_eq : (box29675_6_gram41_left.bind (run row29675Orientation.signs 32 0x20b5b2a5b0a5ba85a275b075a07550a45074a85475a3a853a253735275a0a470a450a840a540a5b6b7a673a565727352b8915341403175a07680a4507540a5b6708260826572653243817680328087408310)) = box29675_6_gram42_run0 := by decide +kernel

private def box29675_6_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram42_run0.bind (run row29675Orientation.signs 9 0x20b5b2a5b0a5ba85a275b075a07550a45074))).map Grid.toRows)
private def box29675_6_gram42_run32 : Option (Grid 12) := box29675_6_gram42_run32Rows.map Grid.ofRows
private theorem box29675_6_gram42_run32_eq : (box29675_6_gram42_run0.bind (run row29675Orientation.signs 9 0x20b5b2a5b0a5ba85a275b075a07550a45074)) = box29675_6_gram42_run32 := by decide +kernel

private theorem box29675_6_gram42_run : box29675_6_gram41_left.bind (run row29675Orientation.signs 41 0x20b5b2a5b0a5ba85a275b075a07550a45074a85475a3a853a253735275a0a470a450a840a540a5b6b7a673a565727352b8915341403175a07680a4507540a5b6708260826572653243817680328087408310) = box29675_6_gram42_run32 :=
  run_from_eq row29675Orientation.signs 32 9 0x20b5b2a5b0a5ba85a275b075a07550a45074a85475a3a853a253735275a0a470a450a840a540a5b6b7a673a565727352b8915341403175a07680a4507540a5b6708260826572653243817680328087408310 box29675_6_gram42_run0_eq (box29675_6_gram42_run32_eq)

def box29675_6_gram42 : Tree 12 := .close 41 0x20b5b2a5b0a5ba85a275b075a07550a45074a85475a3a853a253735275a0a470a450a840a540a5b6b7a673a565727352b8915341403175a07680a4507540a5b6708260826572653243817680328087408310
private theorem box29675_6_gram42_checked : box29675_6_gram42.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram41_left = true :=
  Tree.checkToFrom_close_eq box29675_6_gram42_run (by decide +kernel)

private def box29675_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram41_right.bind (run row29675Orientation.signs 32 0x50a7a5b6a0b5b075b09470826572b7815041403175a0b4a07680a4708740a5407540a5b6b7a6b094718470826572b15265326032438190815081408176803280218087408310))).map Grid.toRows)
private def box29675_6_gram43_run0 : Option (Grid 12) := box29675_6_gram43_run0Rows.map Grid.ofRows
private theorem box29675_6_gram43_run0_eq : (box29675_6_gram41_right.bind (run row29675Orientation.signs 32 0x50a7a5b6a0b5b075b09470826572b7815041403175a0b4a07680a4708740a5407540a5b6b7a6b094718470826572b15265326032438190815081408176803280218087408310)) = box29675_6_gram43_run0 := by decide +kernel

private def box29675_6_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram43_run0.bind (run row29675Orientation.signs 3 0x50a7a5b6a0b5))).map Grid.toRows)
private def box29675_6_gram43_run32 : Option (Grid 12) := box29675_6_gram43_run32Rows.map Grid.ofRows
private theorem box29675_6_gram43_run32_eq : (box29675_6_gram43_run0.bind (run row29675Orientation.signs 3 0x50a7a5b6a0b5)) = box29675_6_gram43_run32 := by decide +kernel

private theorem box29675_6_gram43_run : box29675_6_gram41_right.bind (run row29675Orientation.signs 35 0x50a7a5b6a0b5b075b09470826572b7815041403175a0b4a07680a4708740a5407540a5b6b7a6b094718470826572b15265326032438190815081408176803280218087408310) = box29675_6_gram43_run32 :=
  run_from_eq row29675Orientation.signs 32 3 0x50a7a5b6a0b5b075b09470826572b7815041403175a0b4a07680a4708740a5407540a5b6b7a6b094718470826572b15265326032438190815081408176803280218087408310 box29675_6_gram43_run0_eq (box29675_6_gram43_run32_eq)

def box29675_6_gram43 : Tree 12 := .close 35 0x50a7a5b6a0b5b075b09470826572b7815041403175a0b4a07680a4708740a5407540a5b6b7a6b094718470826572b15265326032438190815081408176803280218087408310
private theorem box29675_6_gram43_checked : box29675_6_gram43.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram41_right = true :=
  Tree.checkToFrom_close_eq box29675_6_gram43_run (by decide +kernel)

def box29675_6_gram41 : Tree 12 := .split 10 0xba40a470b0944031b48575849481548143815081 0 8 (120967629672296) box29675_6_gram42 box29675_6_gram43
private theorem box29675_6_gram41_checked : box29675_6_gram41.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram39_right = true :=
  Tree.checkToFrom_split_eq box29675_6_gram41_run box29675_6_gram41_left_eq box29675_6_gram41_right_eq box29675_6_gram42_checked box29675_6_gram43_checked

def box29675_6_gram39 : Tree 12 := .split 9 0xb7a6ba4076808740b0944031608243818310 1 8 (-84108110911345) box29675_6_gram40 box29675_6_gram41
private theorem box29675_6_gram39_checked : box29675_6_gram39.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram38_left = true :=
  Tree.checkToFrom_split_eq box29675_6_gram39_run box29675_6_gram39_left_eq box29675_6_gram39_right_eq box29675_6_gram40_checked box29675_6_gram41_checked

private def box29675_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram38_right.bind (run row29675Orientation.signs 13 0xb0a4b094b054b4a0a470b450b094908370825081408187408310))).map Grid.toRows)
private def box29675_6_gram44_run0 : Option (Grid 12) := box29675_6_gram44_run0Rows.map Grid.ofRows
private theorem box29675_6_gram44_run0_eq : (box29675_6_gram38_right.bind (run row29675Orientation.signs 13 0xb0a4b094b054b4a0a470b450b094908370825081408187408310)) = box29675_6_gram44_run0 := by decide +kernel

private theorem box29675_6_gram44_run : box29675_6_gram38_right.bind (run row29675Orientation.signs 13 0xb0a4b094b054b4a0a470b450b094908370825081408187408310) = box29675_6_gram44_run0 :=
  box29675_6_gram44_run0_eq

def box29675_6_gram44 : Tree 12 := .close 13 0xb0a4b094b054b4a0a470b450b094908370825081408187408310
private theorem box29675_6_gram44_checked : box29675_6_gram44.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram38_right = true :=
  Tree.checkToFrom_close_eq box29675_6_gram44_run (by decide +kernel)

def box29675_6_gram38 : Tree 12 := .split 9 0xa8414350a150a540b485b185548190815081 0 8 (126640970989321) box29675_6_gram39 box29675_6_gram44
private theorem box29675_6_gram38_checked : box29675_6_gram38.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram37_left = true :=
  Tree.checkToFrom_split_eq box29675_6_gram38_run box29675_6_gram38_left_eq box29675_6_gram38_right_eq box29675_6_gram39_checked box29675_6_gram44_checked

private def box29675_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram37_right.bind (run row29675Orientation.signs 2 0x43505081))).map Grid.toRows)
private def box29675_6_gram45_run0 : Option (Grid 12) := box29675_6_gram45_run0Rows.map Grid.ofRows
private theorem box29675_6_gram45_run0_eq : (box29675_6_gram37_right.bind (run row29675Orientation.signs 2 0x43505081)) = box29675_6_gram45_run0 := by decide +kernel

private theorem box29675_6_gram45_run : box29675_6_gram37_right.bind (run row29675Orientation.signs 2 0x43505081) = box29675_6_gram45_run0 :=
  box29675_6_gram45_run0_eq

private def box29675_6_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram45_run0 0 0 0 8 (126640970989321) false).map Grid.toRows)
private def box29675_6_gram45_left : Option (Grid 12) := box29675_6_gram45_leftRows.map Grid.ofRows
private theorem box29675_6_gram45_left_eq : splitChild? row29675Orientation.signs box29675_6_gram45_run0 0 0 0 8 (126640970989321) false = box29675_6_gram45_left := by decide +kernel

private def box29675_6_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram45_run0 0 0 0 8 (126640970989321) true).map Grid.toRows)
private def box29675_6_gram45_right : Option (Grid 12) := box29675_6_gram45_rightRows.map Grid.ofRows
private theorem box29675_6_gram45_right_eq : splitChild? row29675Orientation.signs box29675_6_gram45_run0 0 0 0 8 (126640970989321) true = box29675_6_gram45_right := by decide +kernel

private def box29675_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram45_left.bind (run row29675Orientation.signs 1 0x6082))).map Grid.toRows)
private def box29675_6_gram46_run0 : Option (Grid 12) := box29675_6_gram46_run0Rows.map Grid.ofRows
private theorem box29675_6_gram46_run0_eq : (box29675_6_gram45_left.bind (run row29675Orientation.signs 1 0x6082)) = box29675_6_gram46_run0 := by decide +kernel

private theorem box29675_6_gram46_run : box29675_6_gram45_left.bind (run row29675Orientation.signs 1 0x6082) = box29675_6_gram46_run0 :=
  box29675_6_gram46_run0_eq

private def box29675_6_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram46_run0 0 0 1 8 (-72463746761279) false).map Grid.toRows)
private def box29675_6_gram46_left : Option (Grid 12) := box29675_6_gram46_leftRows.map Grid.ofRows
private theorem box29675_6_gram46_left_eq : splitChild? row29675Orientation.signs box29675_6_gram46_run0 0 0 1 8 (-72463746761279) false = box29675_6_gram46_left := by decide +kernel

private def box29675_6_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram46_run0 0 0 1 8 (-72463746761279) true).map Grid.toRows)
private def box29675_6_gram46_right : Option (Grid 12) := box29675_6_gram46_rightRows.map Grid.ofRows
private theorem box29675_6_gram46_right_eq : splitChild? row29675Orientation.signs box29675_6_gram46_run0 0 0 1 8 (-72463746761279) true = box29675_6_gram46_right := by decide +kernel

private def box29675_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram46_left.bind (run row29675Orientation.signs 10 0xba40b094a4704031b485b1855481438190818310))).map Grid.toRows)
private def box29675_6_gram47_run0 : Option (Grid 12) := box29675_6_gram47_run0Rows.map Grid.ofRows
private theorem box29675_6_gram47_run0_eq : (box29675_6_gram46_left.bind (run row29675Orientation.signs 10 0xba40b094a4704031b485b1855481438190818310)) = box29675_6_gram47_run0 := by decide +kernel

private theorem box29675_6_gram47_run : box29675_6_gram46_left.bind (run row29675Orientation.signs 10 0xba40b094a4704031b485b1855481438190818310) = box29675_6_gram47_run0 :=
  box29675_6_gram47_run0_eq

private def box29675_6_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram47_run0 0 0 0 8 (120967629672296) false).map Grid.toRows)
private def box29675_6_gram47_left : Option (Grid 12) := box29675_6_gram47_leftRows.map Grid.ofRows
private theorem box29675_6_gram47_left_eq : splitChild? row29675Orientation.signs box29675_6_gram47_run0 0 0 0 8 (120967629672296) false = box29675_6_gram47_left := by decide +kernel

private def box29675_6_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram47_run0 0 0 0 8 (120967629672296) true).map Grid.toRows)
private def box29675_6_gram47_right : Option (Grid 12) := box29675_6_gram47_rightRows.map Grid.ofRows
private theorem box29675_6_gram47_right_eq : splitChild? row29675Orientation.signs box29675_6_gram47_run0 0 0 0 8 (120967629672296) true = box29675_6_gram47_right := by decide +kernel

private def box29675_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram47_left.bind (run row29675Orientation.signs 19 0xb075b0a47584b7815081b7a0a470b450ba408740b7a6b0947184508490834081768087408310))).map Grid.toRows)
private def box29675_6_gram48_run0 : Option (Grid 12) := box29675_6_gram48_run0Rows.map Grid.ofRows
private theorem box29675_6_gram48_run0_eq : (box29675_6_gram47_left.bind (run row29675Orientation.signs 19 0xb075b0a47584b7815081b7a0a470b450ba408740b7a6b0947184508490834081768087408310)) = box29675_6_gram48_run0 := by decide +kernel

private theorem box29675_6_gram48_run : box29675_6_gram47_left.bind (run row29675Orientation.signs 19 0xb075b0a47584b7815081b7a0a470b450ba408740b7a6b0947184508490834081768087408310) = box29675_6_gram48_run0 :=
  box29675_6_gram48_run0_eq

def box29675_6_gram48 : Tree 12 := .close 19 0xb075b0a47584b7815081b7a0a470b450ba408740b7a6b0947184508490834081768087408310
private theorem box29675_6_gram48_checked : box29675_6_gram48.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram47_left = true :=
  Tree.checkToFrom_close_eq box29675_6_gram48_run (by decide +kernel)

private def box29675_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram47_right.bind (run row29675Orientation.signs 32 0x52b6b2a5a275a25375a0ba40a54065a7a5b6657275a0a450a540a5b6b09465727680a470ba4087407540b485b89153414031758470826532438190815081328087408310))).map Grid.toRows)
private def box29675_6_gram49_run0 : Option (Grid 12) := box29675_6_gram49_run0Rows.map Grid.ofRows
private theorem box29675_6_gram49_run0_eq : (box29675_6_gram47_right.bind (run row29675Orientation.signs 32 0x52b6b2a5a275a25375a0ba40a54065a7a5b6657275a0a450a540a5b6b09465727680a470ba4087407540b485b89153414031758470826532438190815081328087408310)) = box29675_6_gram49_run0 := by decide +kernel

private def box29675_6_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram49_run0.bind (run row29675Orientation.signs 2 0x52b6b2a5))).map Grid.toRows)
private def box29675_6_gram49_run32 : Option (Grid 12) := box29675_6_gram49_run32Rows.map Grid.ofRows
private theorem box29675_6_gram49_run32_eq : (box29675_6_gram49_run0.bind (run row29675Orientation.signs 2 0x52b6b2a5)) = box29675_6_gram49_run32 := by decide +kernel

private theorem box29675_6_gram49_run : box29675_6_gram47_right.bind (run row29675Orientation.signs 34 0x52b6b2a5a275a25375a0ba40a54065a7a5b6657275a0a450a540a5b6b09465727680a470ba4087407540b485b89153414031758470826532438190815081328087408310) = box29675_6_gram49_run32 :=
  run_from_eq row29675Orientation.signs 32 2 0x52b6b2a5a275a25375a0ba40a54065a7a5b6657275a0a450a540a5b6b09465727680a470ba4087407540b485b89153414031758470826532438190815081328087408310 box29675_6_gram49_run0_eq (box29675_6_gram49_run32_eq)

def box29675_6_gram49 : Tree 12 := .close 34 0x52b6b2a5a275a25375a0ba40a54065a7a5b6657275a0a450a540a5b6b09465727680a470ba4087407540b485b89153414031758470826532438190815081328087408310
private theorem box29675_6_gram49_checked : box29675_6_gram49.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram47_right = true :=
  Tree.checkToFrom_close_eq box29675_6_gram49_run (by decide +kernel)

def box29675_6_gram47 : Tree 12 := .split 10 0xba40b094a4704031b485b1855481438190818310 0 8 (120967629672296) box29675_6_gram48 box29675_6_gram49
private theorem box29675_6_gram47_checked : box29675_6_gram47.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram46_left = true :=
  Tree.checkToFrom_split_eq box29675_6_gram47_run box29675_6_gram47_left_eq box29675_6_gram47_right_eq box29675_6_gram48_checked box29675_6_gram49_checked

private def box29675_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram46_right.bind (run row29675Orientation.signs 32 0x81522180215050a7a5b652b6b2a5ba85a27575847082657287a075a0a280a840a540a5b67584a0937082657287a07680a480a470ba40a940a84087407540b0945084a893a85340814031a940a540b48575849083653254814381508132808310))).map Grid.toRows)
private def box29675_6_gram50_run0 : Option (Grid 12) := box29675_6_gram50_run0Rows.map Grid.ofRows
private theorem box29675_6_gram50_run0_eq : (box29675_6_gram46_right.bind (run row29675Orientation.signs 32 0x81522180215050a7a5b652b6b2a5ba85a27575847082657287a075a0a280a840a540a5b67584a0937082657287a07680a480a470ba40a940a84087407540b0945084a893a85340814031a940a540b48575849083653254814381508132808310)) = box29675_6_gram50_run0 := by decide +kernel

private def box29675_6_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram50_run0.bind (run row29675Orientation.signs 16 0x81522180215050a7a5b652b6b2a5ba85a27575847082657287a075a0a280a840))).map Grid.toRows)
private def box29675_6_gram50_run32 : Option (Grid 12) := box29675_6_gram50_run32Rows.map Grid.ofRows
private theorem box29675_6_gram50_run32_eq : (box29675_6_gram50_run0.bind (run row29675Orientation.signs 16 0x81522180215050a7a5b652b6b2a5ba85a27575847082657287a075a0a280a840)) = box29675_6_gram50_run32 := by decide +kernel

private theorem box29675_6_gram50_run : box29675_6_gram46_right.bind (run row29675Orientation.signs 48 0x81522180215050a7a5b652b6b2a5ba85a27575847082657287a075a0a280a840a540a5b67584a0937082657287a07680a480a470ba40a940a84087407540b0945084a893a85340814031a940a540b48575849083653254814381508132808310) = box29675_6_gram50_run32 :=
  run_from_eq row29675Orientation.signs 32 16 0x81522180215050a7a5b652b6b2a5ba85a27575847082657287a075a0a280a840a540a5b67584a0937082657287a07680a480a470ba40a940a84087407540b0945084a893a85340814031a940a540b48575849083653254814381508132808310 box29675_6_gram50_run0_eq (box29675_6_gram50_run32_eq)

def box29675_6_gram50 : Tree 12 := .close 48 0x81522180215050a7a5b652b6b2a5ba85a27575847082657287a075a0a280a840a540a5b67584a0937082657287a07680a480a470ba40a940a84087407540b0945084a893a85340814031a940a540b48575849083653254814381508132808310
private theorem box29675_6_gram50_checked : box29675_6_gram50.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram46_right = true :=
  Tree.checkToFrom_close_eq box29675_6_gram50_run (by decide +kernel)

def box29675_6_gram46 : Tree 12 := .split 1 0x6082 1 8 (-72463746761279) box29675_6_gram47 box29675_6_gram50
private theorem box29675_6_gram46_checked : box29675_6_gram46.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram45_left = true :=
  Tree.checkToFrom_split_eq box29675_6_gram46_run box29675_6_gram46_left_eq box29675_6_gram46_right_eq box29675_6_gram47_checked box29675_6_gram50_checked

private def box29675_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram45_right.bind (run row29675Orientation.signs 5 0xa4707082908187408310))).map Grid.toRows)
private def box29675_6_gram51_run0 : Option (Grid 12) := box29675_6_gram51_run0Rows.map Grid.ofRows
private theorem box29675_6_gram51_run0_eq : (box29675_6_gram45_right.bind (run row29675Orientation.signs 5 0xa4707082908187408310)) = box29675_6_gram51_run0 := by decide +kernel

private theorem box29675_6_gram51_run : box29675_6_gram45_right.bind (run row29675Orientation.signs 5 0xa4707082908187408310) = box29675_6_gram51_run0 :=
  box29675_6_gram51_run0_eq

private def box29675_6_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram51_run0 0 0 1 8 (-72463746761279) false).map Grid.toRows)
private def box29675_6_gram51_left : Option (Grid 12) := box29675_6_gram51_leftRows.map Grid.ofRows
private theorem box29675_6_gram51_left_eq : splitChild? row29675Orientation.signs box29675_6_gram51_run0 0 0 1 8 (-72463746761279) false = box29675_6_gram51_left := by decide +kernel

private def box29675_6_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram51_run0 0 0 1 8 (-72463746761279) true).map Grid.toRows)
private def box29675_6_gram51_right : Option (Grid 12) := box29675_6_gram51_rightRows.map Grid.ofRows
private theorem box29675_6_gram51_right_eq : splitChild? row29675Orientation.signs box29675_6_gram51_run0 0 0 1 8 (-72463746761279) true = box29675_6_gram51_right := by decide +kernel

private def box29675_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram51_left.bind (run row29675Orientation.signs 32 0x20b5b0a5b275b07575a0b750b740a540a5b6b7a6b09465727681b4a0a470ba4087407540b0944031b485718461836532b8915481438190815081328061808310))).map Grid.toRows)
private def box29675_6_gram52_run0 : Option (Grid 12) := box29675_6_gram52_run0Rows.map Grid.ofRows
private theorem box29675_6_gram52_run0_eq : (box29675_6_gram51_left.bind (run row29675Orientation.signs 32 0x20b5b0a5b275b07575a0b750b740a540a5b6b7a6b09465727681b4a0a470ba4087407540b0944031b485718461836532b8915481438190815081328061808310)) = box29675_6_gram52_run0 := by decide +kernel

private theorem box29675_6_gram52_run : box29675_6_gram51_left.bind (run row29675Orientation.signs 32 0x20b5b0a5b275b07575a0b750b740a540a5b6b7a6b09465727681b4a0a470ba4087407540b0944031b485718461836532b8915481438190815081328061808310) = box29675_6_gram52_run0 :=
  box29675_6_gram52_run0_eq

def box29675_6_gram52 : Tree 12 := .close 32 0x20b5b0a5b275b07575a0b750b740a540a5b6b7a6b09465727681b4a0a470ba4087407540b0944031b485718461836532b8915481438190815081328061808310
private theorem box29675_6_gram52_checked : box29675_6_gram52.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram51_left = true :=
  Tree.checkToFrom_close_eq box29675_6_gram52_run (by decide +kernel)

private def box29675_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram51_right.bind (run row29675Orientation.signs 14 0xa253ba40a5407540b485b0944031b895b48575849581548143815081))).map Grid.toRows)
private def box29675_6_gram53_run0 : Option (Grid 12) := box29675_6_gram53_run0Rows.map Grid.ofRows
private theorem box29675_6_gram53_run0_eq : (box29675_6_gram51_right.bind (run row29675Orientation.signs 14 0xa253ba40a5407540b485b0944031b895b48575849581548143815081)) = box29675_6_gram53_run0 := by decide +kernel

private theorem box29675_6_gram53_run : box29675_6_gram51_right.bind (run row29675Orientation.signs 14 0xa253ba40a5407540b485b0944031b895b48575849581548143815081) = box29675_6_gram53_run0 :=
  box29675_6_gram53_run0_eq

private def box29675_6_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram53_run0 0 0 0 8 (132314312306346) false).map Grid.toRows)
private def box29675_6_gram53_left : Option (Grid 12) := box29675_6_gram53_leftRows.map Grid.ofRows
private theorem box29675_6_gram53_left_eq : splitChild? row29675Orientation.signs box29675_6_gram53_run0 0 0 0 8 (132314312306346) false = box29675_6_gram53_left := by decide +kernel

private def box29675_6_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram53_run0 0 0 0 8 (132314312306346) true).map Grid.toRows)
private def box29675_6_gram53_right : Option (Grid 12) := box29675_6_gram53_rightRows.map Grid.ofRows
private theorem box29675_6_gram53_right_eq : splitChild? row29675Orientation.signs box29675_6_gram53_run0 0 0 0 8 (132314312306346) true = box29675_6_gram53_right := by decide +kernel

private def box29675_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram53_left.bind (run row29675Orientation.signs 32 0x20b5b0a5ba75b275b075a07550a475a0b750a450ba40a540a5b6b7a6b09476a2657275a07680a470a45087407540a5b6b485a2756572b891403175a07680a5b660826572b1526532438176803280218087408310))).map Grid.toRows)
private def box29675_6_gram54_run0 : Option (Grid 12) := box29675_6_gram54_run0Rows.map Grid.ofRows
private theorem box29675_6_gram54_run0_eq : (box29675_6_gram53_left.bind (run row29675Orientation.signs 32 0x20b5b0a5ba75b275b075a07550a475a0b750a450ba40a540a5b6b7a6b09476a2657275a07680a470a45087407540a5b6b485a2756572b891403175a07680a5b660826572b1526532438176803280218087408310)) = box29675_6_gram54_run0 := by decide +kernel

private def box29675_6_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram54_run0.bind (run row29675Orientation.signs 10 0x20b5b0a5ba75b275b075a07550a475a0b750a450))).map Grid.toRows)
private def box29675_6_gram54_run32 : Option (Grid 12) := box29675_6_gram54_run32Rows.map Grid.ofRows
private theorem box29675_6_gram54_run32_eq : (box29675_6_gram54_run0.bind (run row29675Orientation.signs 10 0x20b5b0a5ba75b275b075a07550a475a0b750a450)) = box29675_6_gram54_run32 := by decide +kernel

private theorem box29675_6_gram54_run : box29675_6_gram53_left.bind (run row29675Orientation.signs 42 0x20b5b0a5ba75b275b075a07550a475a0b750a450ba40a540a5b6b7a6b09476a2657275a07680a470a45087407540a5b6b485a2756572b891403175a07680a5b660826572b1526532438176803280218087408310) = box29675_6_gram54_run32 :=
  run_from_eq row29675Orientation.signs 32 10 0x20b5b0a5ba75b275b075a07550a475a0b750a450ba40a540a5b6b7a6b09476a2657275a07680a470a45087407540a5b6b485a2756572b891403175a07680a5b660826572b1526532438176803280218087408310 box29675_6_gram54_run0_eq (box29675_6_gram54_run32_eq)

def box29675_6_gram54 : Tree 12 := .close 42 0x20b5b0a5ba75b275b075a07550a475a0b750a450ba40a540a5b6b7a6b09476a2657275a07680a470a45087407540a5b6b485a2756572b891403175a07680a5b660826572b1526532438176803280218087408310
private theorem box29675_6_gram54_checked : box29675_6_gram54.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram53_left = true :=
  Tree.checkToFrom_close_eq box29675_6_gram54_run (by decide +kernel)

private def box29675_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram53_right.bind (run row29675Orientation.signs 27 0xb075b0a4b094b470a470b750b450a450a5b6b7a6b094b754657276324031b4a0a4707350b09470826532438190815081328087408310))).map Grid.toRows)
private def box29675_6_gram55_run0 : Option (Grid 12) := box29675_6_gram55_run0Rows.map Grid.ofRows
private theorem box29675_6_gram55_run0_eq : (box29675_6_gram53_right.bind (run row29675Orientation.signs 27 0xb075b0a4b094b470a470b750b450a450a5b6b7a6b094b754657276324031b4a0a4707350b09470826532438190815081328087408310)) = box29675_6_gram55_run0 := by decide +kernel

private theorem box29675_6_gram55_run : box29675_6_gram53_right.bind (run row29675Orientation.signs 27 0xb075b0a4b094b470a470b750b450a450a5b6b7a6b094b754657276324031b4a0a4707350b09470826532438190815081328087408310) = box29675_6_gram55_run0 :=
  box29675_6_gram55_run0_eq

def box29675_6_gram55 : Tree 12 := .close 27 0xb075b0a4b094b470a470b750b450a450a5b6b7a6b094b754657276324031b4a0a4707350b09470826532438190815081328087408310
private theorem box29675_6_gram55_checked : box29675_6_gram55.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram53_right = true :=
  Tree.checkToFrom_close_eq box29675_6_gram55_run (by decide +kernel)

def box29675_6_gram53 : Tree 12 := .split 14 0xa253ba40a5407540b485b0944031b895b48575849581548143815081 0 8 (132314312306346) box29675_6_gram54 box29675_6_gram55
private theorem box29675_6_gram53_checked : box29675_6_gram53.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram51_right = true :=
  Tree.checkToFrom_split_eq box29675_6_gram53_run box29675_6_gram53_left_eq box29675_6_gram53_right_eq box29675_6_gram54_checked box29675_6_gram55_checked

def box29675_6_gram51 : Tree 12 := .split 5 0xa4707082908187408310 1 8 (-72463746761279) box29675_6_gram52 box29675_6_gram53
private theorem box29675_6_gram51_checked : box29675_6_gram51.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram45_right = true :=
  Tree.checkToFrom_split_eq box29675_6_gram51_run box29675_6_gram51_left_eq box29675_6_gram51_right_eq box29675_6_gram52_checked box29675_6_gram53_checked

def box29675_6_gram45 : Tree 12 := .split 2 0x43505081 0 8 (126640970989321) box29675_6_gram46 box29675_6_gram51
private theorem box29675_6_gram45_checked : box29675_6_gram45.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram37_right = true :=
  Tree.checkToFrom_split_eq box29675_6_gram45_run box29675_6_gram45_left_eq box29675_6_gram45_right_eq box29675_6_gram46_checked box29675_6_gram51_checked

def box29675_6_gram37 : Tree 12 := .split 1 0x6082 1 8 (-78285928836312) box29675_6_gram38 box29675_6_gram45
private theorem box29675_6_gram37_checked : box29675_6_gram37.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram36_left = true :=
  Tree.checkToFrom_split_eq box29675_6_gram37_run box29675_6_gram37_left_eq box29675_6_gram37_right_eq box29675_6_gram38_checked box29675_6_gram45_checked

private def box29675_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram36_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_6_gram56_run0 : Option (Grid 12) := box29675_6_gram56_run0Rows.map Grid.ofRows
private theorem box29675_6_gram56_run0_eq : (box29675_6_gram36_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_6_gram56_run0 := by decide +kernel

private theorem box29675_6_gram56_run : box29675_6_gram36_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_6_gram56_run0 :=
  box29675_6_gram56_run0_eq

def box29675_6_gram56 : Tree 12 := .close 1 0x8210
private theorem box29675_6_gram56_checked : box29675_6_gram56.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram36_right = true :=
  Tree.checkToFrom_close_eq box29675_6_gram56_run (by decide +kernel)

def box29675_6_gram36 : Tree 12 := .split 2 0x95415481 0 8 (137987653623371) box29675_6_gram37 box29675_6_gram56
private theorem box29675_6_gram36_checked : box29675_6_gram36.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram34_right = true :=
  Tree.checkToFrom_split_eq box29675_6_gram36_run box29675_6_gram36_left_eq box29675_6_gram36_right_eq box29675_6_gram37_checked box29675_6_gram56_checked

def box29675_6_gram34 : Tree 12 := .split 0 0x0 1 8 (-89930292986378) box29675_6_gram35 box29675_6_gram36
private theorem box29675_6_gram34_checked : box29675_6_gram34.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram33_left = true :=
  Tree.checkToFrom_split_eq box29675_6_gram34_run box29675_6_gram34_left_eq box29675_6_gram34_right_eq box29675_6_gram35_checked box29675_6_gram36_checked

private def box29675_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram33_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_6_gram57_run0 : Option (Grid 12) := box29675_6_gram57_run0Rows.map Grid.ofRows
private theorem box29675_6_gram57_run0_eq : (box29675_6_gram33_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_6_gram57_run0 := by decide +kernel

private theorem box29675_6_gram57_run : box29675_6_gram33_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_6_gram57_run0 :=
  box29675_6_gram57_run0_eq

def box29675_6_gram57 : Tree 12 := .close 1 0x8210
private theorem box29675_6_gram57_checked : box29675_6_gram57.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram33_right = true :=
  Tree.checkToFrom_close_eq box29675_6_gram57_run (by decide +kernel)

def box29675_6_gram33 : Tree 12 := .split 6 0xa541a1747184b89154819081 0 8 (160681018891471) box29675_6_gram34 box29675_6_gram57
private theorem box29675_6_gram33_checked : box29675_6_gram33.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram32_left = true :=
  Tree.checkToFrom_split_eq box29675_6_gram33_run box29675_6_gram33_left_eq box29675_6_gram33_right_eq box29675_6_gram34_checked box29675_6_gram57_checked

private def box29675_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram32_right.bind (run row29675Orientation.signs 7 0x8154548181545481954181545481))).map Grid.toRows)
private def box29675_6_gram58_run0 : Option (Grid 12) := box29675_6_gram58_run0Rows.map Grid.ofRows
private theorem box29675_6_gram58_run0_eq : (box29675_6_gram32_right.bind (run row29675Orientation.signs 7 0x8154548181545481954181545481)) = box29675_6_gram58_run0 := by decide +kernel

private theorem box29675_6_gram58_run : box29675_6_gram32_right.bind (run row29675Orientation.signs 7 0x8154548181545481954181545481) = box29675_6_gram58_run0 :=
  box29675_6_gram58_run0_eq

private def box29675_6_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram58_run0 0 0 0 8 (142398368735606) false).map Grid.toRows)
private def box29675_6_gram58_left : Option (Grid 12) := box29675_6_gram58_leftRows.map Grid.ofRows
private theorem box29675_6_gram58_left_eq : splitChild? row29675Orientation.signs box29675_6_gram58_run0 0 0 0 8 (142398368735606) false = box29675_6_gram58_left := by decide +kernel

private def box29675_6_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram58_run0 0 0 0 8 (142398368735606) true).map Grid.toRows)
private def box29675_6_gram58_right : Option (Grid 12) := box29675_6_gram58_rightRows.map Grid.ofRows
private theorem box29675_6_gram58_right_eq : splitChild? row29675Orientation.signs box29675_6_gram58_run0 0 0 0 8 (142398368735606) true = box29675_6_gram58_right := by decide +kernel

private def box29675_6_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram58_left.bind (run row29675Orientation.signs 19 0xb75494817540b485815454819081508140314350b8958154b891958154814381508181545481))).map Grid.toRows)
private def box29675_6_gram59_run0 : Option (Grid 12) := box29675_6_gram59_run0Rows.map Grid.ofRows
private theorem box29675_6_gram59_run0_eq : (box29675_6_gram58_left.bind (run row29675Orientation.signs 19 0xb75494817540b485815454819081508140314350b8958154b891958154814381508181545481)) = box29675_6_gram59_run0 := by decide +kernel

private theorem box29675_6_gram59_run : box29675_6_gram58_left.bind (run row29675Orientation.signs 19 0xb75494817540b485815454819081508140314350b8958154b891958154814381508181545481) = box29675_6_gram59_run0 :=
  box29675_6_gram59_run0_eq

private def box29675_6_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram59_run0 0 0 0 8 (128846328545439) false).map Grid.toRows)
private def box29675_6_gram59_left : Option (Grid 12) := box29675_6_gram59_leftRows.map Grid.ofRows
private theorem box29675_6_gram59_left_eq : splitChild? row29675Orientation.signs box29675_6_gram59_run0 0 0 0 8 (128846328545439) false = box29675_6_gram59_left := by decide +kernel

private def box29675_6_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram59_run0 0 0 0 8 (128846328545439) true).map Grid.toRows)
private def box29675_6_gram59_right : Option (Grid 12) := box29675_6_gram59_rightRows.map Grid.ofRows
private theorem box29675_6_gram59_right_eq : splitChild? row29675Orientation.signs box29675_6_gram59_run0 0 0 0 8 (128846328545439) true = box29675_6_gram59_right := by decide +kernel

private def box29675_6_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram59_left.bind (run row29675Orientation.signs 20 0x50b7b7a6b0a4b094a09350817680a470b750b450ba40a94087407540b09450849083608240818310))).map Grid.toRows)
private def box29675_6_gram60_run0 : Option (Grid 12) := box29675_6_gram60_run0Rows.map Grid.ofRows
private theorem box29675_6_gram60_run0_eq : (box29675_6_gram59_left.bind (run row29675Orientation.signs 20 0x50b7b7a6b0a4b094a09350817680a470b750b450ba40a94087407540b09450849083608240818310)) = box29675_6_gram60_run0 := by decide +kernel

private theorem box29675_6_gram60_run : box29675_6_gram59_left.bind (run row29675Orientation.signs 20 0x50b7b7a6b0a4b094a09350817680a470b750b450ba40a94087407540b09450849083608240818310) = box29675_6_gram60_run0 :=
  box29675_6_gram60_run0_eq

def box29675_6_gram60 : Tree 12 := .close 20 0x50b7b7a6b0a4b094a09350817680a470b750b450ba40a94087407540b09450849083608240818310
private theorem box29675_6_gram60_checked : box29675_6_gram60.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram59_left = true :=
  Tree.checkToFrom_close_eq box29675_6_gram60_run (by decide +kernel)

private def box29675_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram59_right.bind (run row29675Orientation.signs 31 0x70b5b075b0a47540b0a7b7a676324031b470a470b7507350435032507540b7a6b09476325341403173503250ba407540b094708243819081508187408310))).map Grid.toRows)
private def box29675_6_gram61_run0 : Option (Grid 12) := box29675_6_gram61_run0Rows.map Grid.ofRows
private theorem box29675_6_gram61_run0_eq : (box29675_6_gram59_right.bind (run row29675Orientation.signs 31 0x70b5b075b0a47540b0a7b7a676324031b470a470b7507350435032507540b7a6b09476325341403173503250ba407540b094708243819081508187408310)) = box29675_6_gram61_run0 := by decide +kernel

private theorem box29675_6_gram61_run : box29675_6_gram59_right.bind (run row29675Orientation.signs 31 0x70b5b075b0a47540b0a7b7a676324031b470a470b7507350435032507540b7a6b09476325341403173503250ba407540b094708243819081508187408310) = box29675_6_gram61_run0 :=
  box29675_6_gram61_run0_eq

def box29675_6_gram61 : Tree 12 := .close 31 0x70b5b075b0a47540b0a7b7a676324031b470a470b7507350435032507540b7a6b09476325341403173503250ba407540b094708243819081508187408310
private theorem box29675_6_gram61_checked : box29675_6_gram61.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram59_right = true :=
  Tree.checkToFrom_close_eq box29675_6_gram61_run (by decide +kernel)

def box29675_6_gram59 : Tree 12 := .split 19 0xb75494817540b485815454819081508140314350b8958154b891958154814381508181545481 0 8 (128846328545439) box29675_6_gram60 box29675_6_gram61
private theorem box29675_6_gram59_checked : box29675_6_gram59.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram58_left = true :=
  Tree.checkToFrom_split_eq box29675_6_gram59_run box29675_6_gram59_left_eq box29675_6_gram59_right_eq box29675_6_gram60_checked box29675_6_gram61_checked

private def box29675_6_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram58_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_6_gram62_run0 : Option (Grid 12) := box29675_6_gram62_run0Rows.map Grid.ofRows
private theorem box29675_6_gram62_run0_eq : (box29675_6_gram58_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_6_gram62_run0 := by decide +kernel

private theorem box29675_6_gram62_run : box29675_6_gram58_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_6_gram62_run0 :=
  box29675_6_gram62_run0_eq

def box29675_6_gram62 : Tree 12 := .close 1 0x8210
private theorem box29675_6_gram62_checked : box29675_6_gram62.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram58_right = true :=
  Tree.checkToFrom_close_eq box29675_6_gram62_run (by decide +kernel)

def box29675_6_gram58 : Tree 12 := .split 7 0x8154548181545481954181545481 0 8 (142398368735606) box29675_6_gram59 box29675_6_gram62
private theorem box29675_6_gram58_checked : box29675_6_gram58.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram32_right = true :=
  Tree.checkToFrom_split_eq box29675_6_gram58_run box29675_6_gram58_left_eq box29675_6_gram58_right_eq box29675_6_gram59_checked box29675_6_gram62_checked

def box29675_6_gram32 : Tree 12 := .split 1 0x8740 1 8 (-66641564686245) box29675_6_gram33 box29675_6_gram58
theorem box29675_6_gram32_checked : box29675_6_gram32.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box29675_6_gram32_run box29675_6_gram32_left_eq box29675_6_gram32_right_eq box29675_6_gram33_checked box29675_6_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
