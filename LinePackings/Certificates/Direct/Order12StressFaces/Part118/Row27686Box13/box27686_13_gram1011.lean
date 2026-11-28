module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_13_gram1011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram981_right.bind (run row27686Orientation.signs 14 0x321063722130321021739230213032102173537121303210217375a1))).map Grid.toRows)
private def box27686_13_gram1011_run0 : Option (Grid 12) := box27686_13_gram1011_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1011_run0_eq : (box27686_13_gram981_right.bind (run row27686Orientation.signs 14 0x321063722130321021739230213032102173537121303210217375a1)) = box27686_13_gram1011_run0 := by decide +kernel

private theorem box27686_13_gram1011_run : box27686_13_gram981_right.bind (run row27686Orientation.signs 14 0x321063722130321021739230213032102173537121303210217375a1) = box27686_13_gram1011_run0 :=
  box27686_13_gram1011_run0_eq

private def box27686_13_gram1011_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1011_run0 0 0 1 10 (136710626180799) false).map Grid.toRows)
private def box27686_13_gram1011_left : Option (Grid 12) := box27686_13_gram1011_leftRows.map Grid.ofRows
private theorem box27686_13_gram1011_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1011_run0 0 0 1 10 (136710626180799) false = box27686_13_gram1011_left := by decide +kernel

private def box27686_13_gram1011_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1011_run0 0 0 1 10 (136710626180799) true).map Grid.toRows)
private def box27686_13_gram1011_right : Option (Grid 12) := box27686_13_gram1011_rightRows.map Grid.ofRows
private theorem box27686_13_gram1011_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1011_run0 0 0 1 10 (136710626180799) true = box27686_13_gram1011_right := by decide +kernel

private def box27686_13_gram1012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1011_left.bind (run row27686Orientation.signs 8 0xa653765363525371527375a154a1a471))).map Grid.toRows)
private def box27686_13_gram1012_run0 : Option (Grid 12) := box27686_13_gram1012_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1012_run0_eq : (box27686_13_gram1011_left.bind (run row27686Orientation.signs 8 0xa653765363525371527375a154a1a471)) = box27686_13_gram1012_run0 := by decide +kernel

private theorem box27686_13_gram1012_run : box27686_13_gram1011_left.bind (run row27686Orientation.signs 8 0xa653765363525371527375a154a1a471) = box27686_13_gram1012_run0 :=
  box27686_13_gram1012_run0_eq

private def box27686_13_gram1012_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1012_run0 0 0 3 7 (50635630354203) false).map Grid.toRows)
private def box27686_13_gram1012_left : Option (Grid 12) := box27686_13_gram1012_leftRows.map Grid.ofRows
private theorem box27686_13_gram1012_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1012_run0 0 0 3 7 (50635630354203) false = box27686_13_gram1012_left := by decide +kernel

private def box27686_13_gram1012_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1012_run0 0 0 3 7 (50635630354203) true).map Grid.toRows)
private def box27686_13_gram1012_right : Option (Grid 12) := box27686_13_gram1012_rightRows.map Grid.ofRows
private theorem box27686_13_gram1012_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1012_run0 0 0 3 7 (50635630354203) true = box27686_13_gram1012_right := by decide +kernel

private def box27686_13_gram1013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1012_left.bind (run row27686Orientation.signs 16 0x2130321061a5a6212130321061a5a62161a5a27321732130321043a72173a371))).map Grid.toRows)
private def box27686_13_gram1013_run0 : Option (Grid 12) := box27686_13_gram1013_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1013_run0_eq : (box27686_13_gram1012_left.bind (run row27686Orientation.signs 16 0x2130321061a5a6212130321061a5a62161a5a27321732130321043a72173a371)) = box27686_13_gram1013_run0 := by decide +kernel

private theorem box27686_13_gram1013_run : box27686_13_gram1012_left.bind (run row27686Orientation.signs 16 0x2130321061a5a6212130321061a5a62161a5a27321732130321043a72173a371) = box27686_13_gram1013_run0 :=
  box27686_13_gram1013_run0_eq

private def box27686_13_gram1013_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1013_run0 0 0 1 7 (-32215663721436) false).map Grid.toRows)
private def box27686_13_gram1013_left : Option (Grid 12) := box27686_13_gram1013_leftRows.map Grid.ofRows
private theorem box27686_13_gram1013_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1013_run0 0 0 1 7 (-32215663721436) false = box27686_13_gram1013_left := by decide +kernel

private def box27686_13_gram1013_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1013_run0 0 0 1 7 (-32215663721436) true).map Grid.toRows)
private def box27686_13_gram1013_right : Option (Grid 12) := box27686_13_gram1013_rightRows.map Grid.ofRows
private theorem box27686_13_gram1013_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1013_run0 0 0 1 7 (-32215663721436) true = box27686_13_gram1013_right := by decide +kernel

private def box27686_13_gram1014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1013_left.bind (run row27686Orientation.signs 14 0x9671973191404031617587a3a273914375a1a3715371437170317621))).map Grid.toRows)
private def box27686_13_gram1014_run0 : Option (Grid 12) := box27686_13_gram1014_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1014_run0_eq : (box27686_13_gram1013_left.bind (run row27686Orientation.signs 14 0x9671973191404031617587a3a273914375a1a3715371437170317621)) = box27686_13_gram1014_run0 := by decide +kernel

private theorem box27686_13_gram1014_run : box27686_13_gram1013_left.bind (run row27686Orientation.signs 14 0x9671973191404031617587a3a273914375a1a3715371437170317621) = box27686_13_gram1014_run0 :=
  box27686_13_gram1014_run0_eq

private def box27686_13_gram1014_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1014_run0 0 0 1 10 (125100074796425) false).map Grid.toRows)
private def box27686_13_gram1014_left : Option (Grid 12) := box27686_13_gram1014_leftRows.map Grid.ofRows
private theorem box27686_13_gram1014_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1014_run0 0 0 1 10 (125100074796425) false = box27686_13_gram1014_left := by decide +kernel

private def box27686_13_gram1014_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1014_run0 0 0 1 10 (125100074796425) true).map Grid.toRows)
private def box27686_13_gram1014_right : Option (Grid 12) := box27686_13_gram1014_rightRows.map Grid.ofRows
private theorem box27686_13_gram1014_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1014_run0 0 0 1 10 (125100074796425) true = box27686_13_gram1014_right := by decide +kernel

private def box27686_13_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1014_left.bind (run row27686Orientation.signs 32 0xa29898b692b6a97482a3a9839783b2839283a273a3829671867182619840b39884a798b686a5617587a385a382a380a38573a27382738173a073807387a185a175a1a471a371a621))).map Grid.toRows)
private def box27686_13_gram1015_run0 : Option (Grid 12) := box27686_13_gram1015_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1015_run0_eq : (box27686_13_gram1014_left.bind (run row27686Orientation.signs 32 0xa29898b692b6a97482a3a9839783b2839283a273a3829671867182619840b39884a798b686a5617587a385a382a380a38573a27382738173a073807387a185a175a1a471a371a621)) = box27686_13_gram1015_run0 := by decide +kernel

private def box27686_13_gram1015_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1015_run0.bind (run row27686Orientation.signs 4 0xa29898b692b6a974))).map Grid.toRows)
private def box27686_13_gram1015_run32 : Option (Grid 12) := box27686_13_gram1015_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1015_run32_eq : (box27686_13_gram1015_run0.bind (run row27686Orientation.signs 4 0xa29898b692b6a974)) = box27686_13_gram1015_run32 := by decide +kernel

private theorem box27686_13_gram1015_run : box27686_13_gram1014_left.bind (run row27686Orientation.signs 36 0xa29898b692b6a97482a3a9839783b2839283a273a3829671867182619840b39884a798b686a5617587a385a382a380a38573a27382738173a073807387a185a175a1a471a371a621) = box27686_13_gram1015_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xa29898b692b6a97482a3a9839783b2839283a273a3829671867182619840b39884a798b686a5617587a385a382a380a38573a27382738173a073807387a185a175a1a471a371a621 box27686_13_gram1015_run0_eq (box27686_13_gram1015_run32_eq)

def box27686_13_gram1015 : Tree 12 := .close 36 0xa29898b692b6a97482a3a9839783b2839283a273a3829671867182619840b39884a798b686a5617587a385a382a380a38573a27382738173a073807387a185a175a1a471a371a621
private theorem box27686_13_gram1015_checked : box27686_13_gram1015.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1014_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1015_run (by decide +kernel)

private def box27686_13_gram1016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1014_right.bind (run row27686Orientation.signs 18 0x63b996b8b39898b6967186716371984084a7617587a380a3a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_13_gram1016_run0 : Option (Grid 12) := box27686_13_gram1016_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1016_run0_eq : (box27686_13_gram1014_right.bind (run row27686Orientation.signs 18 0x63b996b8b39898b6967186716371984084a7617587a380a3a073807387a175a1a471a371)) = box27686_13_gram1016_run0 := by decide +kernel

private theorem box27686_13_gram1016_run : box27686_13_gram1014_right.bind (run row27686Orientation.signs 18 0x63b996b8b39898b6967186716371984084a7617587a380a3a073807387a175a1a471a371) = box27686_13_gram1016_run0 :=
  box27686_13_gram1016_run0_eq

def box27686_13_gram1016 : Tree 12 := .close 18 0x63b996b8b39898b6967186716371984084a7617587a380a3a073807387a175a1a471a371
private theorem box27686_13_gram1016_checked : box27686_13_gram1016.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1014_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1016_run (by decide +kernel)

def box27686_13_gram1014 : Tree 12 := .split 14 0x9671973191404031617587a3a273914375a1a3715371437170317621 1 10 (125100074796425) box27686_13_gram1015 box27686_13_gram1016
private theorem box27686_13_gram1014_checked : box27686_13_gram1014.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1013_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1014_run box27686_13_gram1014_left_eq box27686_13_gram1014_right_eq box27686_13_gram1015_checked box27686_13_gram1016_checked

private def box27686_13_gram1017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1013_right.bind (run row27686Orientation.signs 32 0xb193b372b162b271b761b731b39898b6b176617575a3b193b7839143a3828732b781b3818671537182619640914043a7b1766475617587a375a3b193a27382739143a382b38153718261403176216021649096402130321043a7b176b1756175b79475a3b783a382b1625371826197319140213032106175a27382734031762160212130321043a764a5617587a375a3217387a1a6718671a47164715471a371537143717621))).map Grid.toRows)
private def box27686_13_gram1017_run0 : Option (Grid 12) := box27686_13_gram1017_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1017_run0_eq : (box27686_13_gram1013_right.bind (run row27686Orientation.signs 32 0xb193b372b162b271b761b731b39898b6b176617575a3b193b7839143a3828732b781b3818671537182619640914043a7b1766475617587a375a3b193a27382739143a382b38153718261403176216021649096402130321043a7b176b1756175b79475a3b783a382b1625371826197319140213032106175a27382734031762160212130321043a764a5617587a375a3217387a1a6718671a47164715471a371537143717621)) = box27686_13_gram1017_run0 := by decide +kernel

private def box27686_13_gram1017_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1017_run0.bind (run row27686Orientation.signs 32 0xb193b372b162b271b761b731b39898b6b176617575a3b193b7839143a3828732b781b3818671537182619640914043a7b1766475617587a375a3b193a27382739143a382b38153718261403176216021649096402130321043a7b176b1756175b79475a3b783))).map Grid.toRows)
private def box27686_13_gram1017_run32 : Option (Grid 12) := box27686_13_gram1017_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1017_run32_eq : (box27686_13_gram1017_run0.bind (run row27686Orientation.signs 32 0xb193b372b162b271b761b731b39898b6b176617575a3b193b7839143a3828732b781b3818671537182619640914043a7b1766475617587a375a3b193a27382739143a382b38153718261403176216021649096402130321043a7b176b1756175b79475a3b783)) = box27686_13_gram1017_run32 := by decide +kernel

private def box27686_13_gram1017_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1017_run32.bind (run row27686Orientation.signs 19 0xb193b372b162b271b761b731b39898b6b176617575a3b193b7839143a3828732b781b3818671))).map Grid.toRows)
private def box27686_13_gram1017_run64 : Option (Grid 12) := box27686_13_gram1017_run64Rows.map Grid.ofRows
private theorem box27686_13_gram1017_run64_eq : (box27686_13_gram1017_run32.bind (run row27686Orientation.signs 19 0xb193b372b162b271b761b731b39898b6b176617575a3b193b7839143a3828732b781b3818671)) = box27686_13_gram1017_run64 := by decide +kernel

private theorem box27686_13_gram1017_run : box27686_13_gram1013_right.bind (run row27686Orientation.signs 83 0xb193b372b162b271b761b731b39898b6b176617575a3b193b7839143a3828732b781b3818671537182619640914043a7b1766475617587a375a3b193a27382739143a382b38153718261403176216021649096402130321043a7b176b1756175b79475a3b783a382b1625371826197319140213032106175a27382734031762160212130321043a764a5617587a375a3217387a1a6718671a47164715471a371537143717621) = box27686_13_gram1017_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0xb193b372b162b271b761b731b39898b6b176617575a3b193b7839143a3828732b781b3818671537182619640914043a7b1766475617587a375a3b193a27382739143a382b38153718261403176216021649096402130321043a7b176b1756175b79475a3b783a382b1625371826197319140213032106175a27382734031762160212130321043a764a5617587a375a3217387a1a6718671a47164715471a371537143717621 box27686_13_gram1017_run0_eq (run_from_eq row27686Orientation.signs 32 19 0xb193b372b162b271b761b731b39898b6b176617575a3b193b7839143a3828732b781b3818671537182619640914043a7b1766475617587a375a3b193a27382739143a382b38153718261403176216021649096402130321043a7b176b1756175b79475a3b783 box27686_13_gram1017_run32_eq (box27686_13_gram1017_run64_eq))

def box27686_13_gram1017 : Tree 12 := .close 83 0xb193b372b162b271b761b731b39898b6b176617575a3b193b7839143a3828732b781b3818671537182619640914043a7b1766475617587a375a3b193a27382739143a382b38153718261403176216021649096402130321043a7b176b1756175b79475a3b783a382b1625371826197319140213032106175a27382734031762160212130321043a764a5617587a375a3217387a1a6718671a47164715471a371537143717621
private theorem box27686_13_gram1017_checked : box27686_13_gram1017.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1013_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1017_run (by decide +kernel)

def box27686_13_gram1013 : Tree 12 := .split 16 0x2130321061a5a6212130321061a5a62161a5a27321732130321043a72173a371 1 7 (-32215663721436) box27686_13_gram1014 box27686_13_gram1017
private theorem box27686_13_gram1013_checked : box27686_13_gram1013.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1012_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1013_run box27686_13_gram1013_left_eq box27686_13_gram1013_right_eq box27686_13_gram1014_checked box27686_13_gram1017_checked

private def box27686_13_gram1018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1012_right.bind (run row27686Orientation.signs 14 0x61a5a62161a5a621321061a5a621213061a5a273321043a72173a371))).map Grid.toRows)
private def box27686_13_gram1018_run0 : Option (Grid 12) := box27686_13_gram1018_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1018_run0_eq : (box27686_13_gram1012_right.bind (run row27686Orientation.signs 14 0x61a5a62161a5a621321061a5a621213061a5a273321043a72173a371)) = box27686_13_gram1018_run0 := by decide +kernel

private theorem box27686_13_gram1018_run : box27686_13_gram1012_right.bind (run row27686Orientation.signs 14 0x61a5a62161a5a621321061a5a621213061a5a273321043a72173a371) = box27686_13_gram1018_run0 :=
  box27686_13_gram1018_run0_eq

private def box27686_13_gram1018_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1018_run0 0 0 1 7 (-32215663721436) false).map Grid.toRows)
private def box27686_13_gram1018_left : Option (Grid 12) := box27686_13_gram1018_leftRows.map Grid.ofRows
private theorem box27686_13_gram1018_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1018_run0 0 0 1 7 (-32215663721436) false = box27686_13_gram1018_left := by decide +kernel

private def box27686_13_gram1018_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1018_run0 0 0 1 7 (-32215663721436) true).map Grid.toRows)
private def box27686_13_gram1018_right : Option (Grid 12) := box27686_13_gram1018_rightRows.map Grid.ofRows
private theorem box27686_13_gram1018_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1018_run0 0 0 1 7 (-32215663721436) true = box27686_13_gram1018_right := by decide +kernel

private def box27686_13_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1018_left.bind (run row27686Orientation.signs 10 0x973191408273403187a39143a371437170317621))).map Grid.toRows)
private def box27686_13_gram1019_run0 : Option (Grid 12) := box27686_13_gram1019_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1019_run0_eq : (box27686_13_gram1018_left.bind (run row27686Orientation.signs 10 0x973191408273403187a39143a371437170317621)) = box27686_13_gram1019_run0 := by decide +kernel

private theorem box27686_13_gram1019_run : box27686_13_gram1018_left.bind (run row27686Orientation.signs 10 0x973191408273403187a39143a371437170317621) = box27686_13_gram1019_run0 :=
  box27686_13_gram1019_run0_eq

private def box27686_13_gram1019_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1019_run0 0 0 1 10 (125100074796425) false).map Grid.toRows)
private def box27686_13_gram1019_left : Option (Grid 12) := box27686_13_gram1019_leftRows.map Grid.ofRows
private theorem box27686_13_gram1019_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1019_run0 0 0 1 10 (125100074796425) false = box27686_13_gram1019_left := by decide +kernel

private def box27686_13_gram1019_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1019_run0 0 0 1 10 (125100074796425) true).map Grid.toRows)
private def box27686_13_gram1019_right : Option (Grid 12) := box27686_13_gram1019_rightRows.map Grid.ofRows
private theorem box27686_13_gram1019_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1019_run0 0 0 1 10 (125100074796425) true = box27686_13_gram1019_right := by decide +kernel

private def box27686_13_gram1020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1019_left.bind (run row27686Orientation.signs 19 0x63b996b8b39898b6967186716371984084a7617587a380a38173a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_13_gram1020_run0 : Option (Grid 12) := box27686_13_gram1020_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1020_run0_eq : (box27686_13_gram1019_left.bind (run row27686Orientation.signs 19 0x63b996b8b39898b6967186716371984084a7617587a380a38173a073807387a175a1a471a371)) = box27686_13_gram1020_run0 := by decide +kernel

private theorem box27686_13_gram1020_run : box27686_13_gram1019_left.bind (run row27686Orientation.signs 19 0x63b996b8b39898b6967186716371984084a7617587a380a38173a073807387a175a1a471a371) = box27686_13_gram1020_run0 :=
  box27686_13_gram1020_run0_eq

def box27686_13_gram1020 : Tree 12 := .close 19 0x63b996b8b39898b6967186716371984084a7617587a380a38173a073807387a175a1a471a371
private theorem box27686_13_gram1020_checked : box27686_13_gram1020.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1019_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1020_run (by decide +kernel)

private def box27686_13_gram1021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1019_right.bind (run row27686Orientation.signs 22 0x81628132826186b996b898b6817396718621984084a7617587a382a3a2738173807387a175a182a1a471a371))).map Grid.toRows)
private def box27686_13_gram1021_run0 : Option (Grid 12) := box27686_13_gram1021_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1021_run0_eq : (box27686_13_gram1019_right.bind (run row27686Orientation.signs 22 0x81628132826186b996b898b6817396718621984084a7617587a382a3a2738173807387a175a182a1a471a371)) = box27686_13_gram1021_run0 := by decide +kernel

private theorem box27686_13_gram1021_run : box27686_13_gram1019_right.bind (run row27686Orientation.signs 22 0x81628132826186b996b898b6817396718621984084a7617587a382a3a2738173807387a175a182a1a471a371) = box27686_13_gram1021_run0 :=
  box27686_13_gram1021_run0_eq

def box27686_13_gram1021 : Tree 12 := .close 22 0x81628132826186b996b898b6817396718621984084a7617587a382a3a2738173807387a175a182a1a471a371
private theorem box27686_13_gram1021_checked : box27686_13_gram1021.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1019_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1021_run (by decide +kernel)

def box27686_13_gram1019 : Tree 12 := .split 10 0x973191408273403187a39143a371437170317621 1 10 (125100074796425) box27686_13_gram1020 box27686_13_gram1021
private theorem box27686_13_gram1019_checked : box27686_13_gram1019.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1018_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1019_run box27686_13_gram1019_left_eq box27686_13_gram1019_right_eq box27686_13_gram1020_checked box27686_13_gram1021_checked

private def box27686_13_gram1022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1018_right.bind (run row27686Orientation.signs 25 0x61a5a67164717621213032102130321064a561754031a62176212130321043a76175a273217375a15471a371437170317621))).map Grid.toRows)
private def box27686_13_gram1022_run0 : Option (Grid 12) := box27686_13_gram1022_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1022_run0_eq : (box27686_13_gram1018_right.bind (run row27686Orientation.signs 25 0x61a5a67164717621213032102130321064a561754031a62176212130321043a76175a273217375a15471a371437170317621)) = box27686_13_gram1022_run0 := by decide +kernel

private theorem box27686_13_gram1022_run : box27686_13_gram1018_right.bind (run row27686Orientation.signs 25 0x61a5a67164717621213032102130321064a561754031a62176212130321043a76175a273217375a15471a371437170317621) = box27686_13_gram1022_run0 :=
  box27686_13_gram1022_run0_eq

private def box27686_13_gram1022_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1022_run0 0 0 1 10 (125100074796425) false).map Grid.toRows)
private def box27686_13_gram1022_left : Option (Grid 12) := box27686_13_gram1022_leftRows.map Grid.ofRows
private theorem box27686_13_gram1022_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1022_run0 0 0 1 10 (125100074796425) false = box27686_13_gram1022_left := by decide +kernel

private def box27686_13_gram1022_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1022_run0 0 0 1 10 (125100074796425) true).map Grid.toRows)
private def box27686_13_gram1022_right : Option (Grid 12) := box27686_13_gram1022_rightRows.map Grid.ofRows
private theorem box27686_13_gram1022_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1022_run0 0 0 1 10 (125100074796425) true = box27686_13_gram1022_right := by decide +kernel

private def box27686_13_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1022_left.bind (run row27686Orientation.signs 18 0x63b8b39898b6867163719840964084a76475617587a38173807387a175a154a1a3716021))).map Grid.toRows)
private def box27686_13_gram1023_run0 : Option (Grid 12) := box27686_13_gram1023_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1023_run0_eq : (box27686_13_gram1022_left.bind (run row27686Orientation.signs 18 0x63b8b39898b6867163719840964084a76475617587a38173807387a175a154a1a3716021)) = box27686_13_gram1023_run0 := by decide +kernel

private theorem box27686_13_gram1023_run : box27686_13_gram1022_left.bind (run row27686Orientation.signs 18 0x63b8b39898b6867163719840964084a76475617587a38173807387a175a154a1a3716021) = box27686_13_gram1023_run0 :=
  box27686_13_gram1023_run0_eq

def box27686_13_gram1023 : Tree 12 := .close 18 0x63b8b39898b6867163719840964084a76475617587a38173807387a175a154a1a3716021
private theorem box27686_13_gram1023_checked : box27686_13_gram1023.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1022_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1023_run (by decide +kernel)

private def box27686_13_gram1024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1022_right.bind (run row27686Orientation.signs 21 0x7362763163b996b8b39898b686719840964084a76475617587a380a3a073807387a175a154a1a3716021))).map Grid.toRows)
private def box27686_13_gram1024_run0 : Option (Grid 12) := box27686_13_gram1024_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1024_run0_eq : (box27686_13_gram1022_right.bind (run row27686Orientation.signs 21 0x7362763163b996b8b39898b686719840964084a76475617587a380a3a073807387a175a154a1a3716021)) = box27686_13_gram1024_run0 := by decide +kernel

private theorem box27686_13_gram1024_run : box27686_13_gram1022_right.bind (run row27686Orientation.signs 21 0x7362763163b996b8b39898b686719840964084a76475617587a380a3a073807387a175a154a1a3716021) = box27686_13_gram1024_run0 :=
  box27686_13_gram1024_run0_eq

def box27686_13_gram1024 : Tree 12 := .close 21 0x7362763163b996b8b39898b686719840964084a76475617587a380a3a073807387a175a154a1a3716021
private theorem box27686_13_gram1024_checked : box27686_13_gram1024.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1022_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1024_run (by decide +kernel)

def box27686_13_gram1022 : Tree 12 := .split 25 0x61a5a67164717621213032102130321064a561754031a62176212130321043a76175a273217375a15471a371437170317621 1 10 (125100074796425) box27686_13_gram1023 box27686_13_gram1024
private theorem box27686_13_gram1022_checked : box27686_13_gram1022.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1018_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1022_run box27686_13_gram1022_left_eq box27686_13_gram1022_right_eq box27686_13_gram1023_checked box27686_13_gram1024_checked

def box27686_13_gram1018 : Tree 12 := .split 14 0x61a5a62161a5a621321061a5a621213061a5a273321043a72173a371 1 7 (-32215663721436) box27686_13_gram1019 box27686_13_gram1022
private theorem box27686_13_gram1018_checked : box27686_13_gram1018.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1012_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1018_run box27686_13_gram1018_left_eq box27686_13_gram1018_right_eq box27686_13_gram1019_checked box27686_13_gram1022_checked

def box27686_13_gram1012 : Tree 12 := .split 8 0xa653765363525371527375a154a1a471 3 7 (50635630354203) box27686_13_gram1013 box27686_13_gram1018
private theorem box27686_13_gram1012_checked : box27686_13_gram1012.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1011_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1012_run box27686_13_gram1012_left_eq box27686_13_gram1012_right_eq box27686_13_gram1013_checked box27686_13_gram1018_checked

private def box27686_13_gram1025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1011_right.bind (run row27686Orientation.signs 9 0x61a5a653765363525371527375a154a1a471))).map Grid.toRows)
private def box27686_13_gram1025_run0 : Option (Grid 12) := box27686_13_gram1025_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1025_run0_eq : (box27686_13_gram1011_right.bind (run row27686Orientation.signs 9 0x61a5a653765363525371527375a154a1a471)) = box27686_13_gram1025_run0 := by decide +kernel

private theorem box27686_13_gram1025_run : box27686_13_gram1011_right.bind (run row27686Orientation.signs 9 0x61a5a653765363525371527375a154a1a471) = box27686_13_gram1025_run0 :=
  box27686_13_gram1025_run0_eq

private def box27686_13_gram1025_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1025_run0 0 0 3 7 (50635630354203) false).map Grid.toRows)
private def box27686_13_gram1025_left : Option (Grid 12) := box27686_13_gram1025_leftRows.map Grid.ofRows
private theorem box27686_13_gram1025_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1025_run0 0 0 3 7 (50635630354203) false = box27686_13_gram1025_left := by decide +kernel

private def box27686_13_gram1025_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1025_run0 0 0 3 7 (50635630354203) true).map Grid.toRows)
private def box27686_13_gram1025_right : Option (Grid 12) := box27686_13_gram1025_rightRows.map Grid.ofRows
private theorem box27686_13_gram1025_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1025_run0 0 0 3 7 (50635630354203) true = box27686_13_gram1025_right := by decide +kernel

private def box27686_13_gram1026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1025_left.bind (run row27686Orientation.signs 21 0x703221303210645121303210617575a3a273217391435371403176212130321043a787a375a32173a371))).map Grid.toRows)
private def box27686_13_gram1026_run0 : Option (Grid 12) := box27686_13_gram1026_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1026_run0_eq : (box27686_13_gram1025_left.bind (run row27686Orientation.signs 21 0x703221303210645121303210617575a3a273217391435371403176212130321043a787a375a32173a371)) = box27686_13_gram1026_run0 := by decide +kernel

private theorem box27686_13_gram1026_run : box27686_13_gram1025_left.bind (run row27686Orientation.signs 21 0x703221303210645121303210617575a3a273217391435371403176212130321043a787a375a32173a371) = box27686_13_gram1026_run0 :=
  box27686_13_gram1026_run0_eq

private def box27686_13_gram1026_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1026_run0 0 0 1 7 (-32215663721436) false).map Grid.toRows)
private def box27686_13_gram1026_left : Option (Grid 12) := box27686_13_gram1026_leftRows.map Grid.ofRows
private theorem box27686_13_gram1026_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1026_run0 0 0 1 7 (-32215663721436) false = box27686_13_gram1026_left := by decide +kernel

private def box27686_13_gram1026_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1026_run0 0 0 1 7 (-32215663721436) true).map Grid.toRows)
private def box27686_13_gram1026_right : Option (Grid 12) := box27686_13_gram1026_rightRows.map Grid.ofRows
private theorem box27686_13_gram1026_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1026_run0 0 0 1 7 (-32215663721436) true = box27686_13_gram1026_right := by decide +kernel

private def box27686_13_gram1027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1026_left.bind (run row27686Orientation.signs 27 0x6490a9409540b7949671a0519731507340317621602191406175957487a375a39143a072a47164715471a37153714371973170317621))).map Grid.toRows)
private def box27686_13_gram1027_run0 : Option (Grid 12) := box27686_13_gram1027_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1027_run0_eq : (box27686_13_gram1026_left.bind (run row27686Orientation.signs 27 0x6490a9409540b7949671a0519731507340317621602191406175957487a375a39143a072a47164715471a37153714371973170317621)) = box27686_13_gram1027_run0 := by decide +kernel

private theorem box27686_13_gram1027_run : box27686_13_gram1026_left.bind (run row27686Orientation.signs 27 0x6490a9409540b7949671a0519731507340317621602191406175957487a375a39143a072a47164715471a37153714371973170317621) = box27686_13_gram1027_run0 :=
  box27686_13_gram1027_run0_eq

private def box27686_13_gram1027_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1027_run0 0 0 1 10 (148321177565173) false).map Grid.toRows)
private def box27686_13_gram1027_left : Option (Grid 12) := box27686_13_gram1027_leftRows.map Grid.ofRows
private theorem box27686_13_gram1027_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1027_run0 0 0 1 10 (148321177565173) false = box27686_13_gram1027_left := by decide +kernel

private def box27686_13_gram1027_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1027_run0 0 0 1 10 (148321177565173) true).map Grid.toRows)
private def box27686_13_gram1027_right : Option (Grid 12) := box27686_13_gram1027_rightRows.map Grid.ofRows
private theorem box27686_13_gram1027_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1027_run0 0 0 1 10 (148321177565173) true = box27686_13_gram1027_right := by decide +kernel

private def box27686_13_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1027_left.bind (run row27686Orientation.signs 32 0xb176b764b493b193b781b371b176b162b781b296b193b16292a0a940b39898b6b29698539543967186715371a0519731762192a0a94091406475617590a3857350739753954387a175a154a1))).map Grid.toRows)
private def box27686_13_gram1028_run0 : Option (Grid 12) := box27686_13_gram1028_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1028_run0_eq : (box27686_13_gram1027_left.bind (run row27686Orientation.signs 32 0xb176b764b493b193b781b371b176b162b781b296b193b16292a0a940b39898b6b29698539543967186715371a0519731762192a0a94091406475617590a3857350739753954387a175a154a1)) = box27686_13_gram1028_run0 := by decide +kernel

private def box27686_13_gram1028_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1028_run0.bind (run row27686Orientation.signs 6 0xb176b764b493b193b781b371))).map Grid.toRows)
private def box27686_13_gram1028_run32 : Option (Grid 12) := box27686_13_gram1028_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1028_run32_eq : (box27686_13_gram1028_run0.bind (run row27686Orientation.signs 6 0xb176b764b493b193b781b371)) = box27686_13_gram1028_run32 := by decide +kernel

private theorem box27686_13_gram1028_run : box27686_13_gram1027_left.bind (run row27686Orientation.signs 38 0xb176b764b493b193b781b371b176b162b781b296b193b16292a0a940b39898b6b29698539543967186715371a0519731762192a0a94091406475617590a3857350739753954387a175a154a1) = box27686_13_gram1028_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xb176b764b493b193b781b371b176b162b781b296b193b16292a0a940b39898b6b29698539543967186715371a0519731762192a0a94091406475617590a3857350739753954387a175a154a1 box27686_13_gram1028_run0_eq (box27686_13_gram1028_run32_eq)

def box27686_13_gram1028 : Tree 12 := .close 38 0xb176b764b493b193b781b371b176b162b781b296b193b16292a0a940b39898b6b29698539543967186715371a0519731762192a0a94091406475617590a3857350739753954387a175a154a1
private theorem box27686_13_gram1028_checked : box27686_13_gram1028.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1027_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1028_run (by decide +kernel)

private def box27686_13_gram1029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1027_right.bind (run row27686Orientation.signs 27 0x63b996b8b39898b6637575a3867153717621984096402130321084a721a76475617587a375a390a380a3a27387a154a180a1a371a031))).map Grid.toRows)
private def box27686_13_gram1029_run0 : Option (Grid 12) := box27686_13_gram1029_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1029_run0_eq : (box27686_13_gram1027_right.bind (run row27686Orientation.signs 27 0x63b996b8b39898b6637575a3867153717621984096402130321084a721a76475617587a375a390a380a3a27387a154a180a1a371a031)) = box27686_13_gram1029_run0 := by decide +kernel

private theorem box27686_13_gram1029_run : box27686_13_gram1027_right.bind (run row27686Orientation.signs 27 0x63b996b8b39898b6637575a3867153717621984096402130321084a721a76475617587a375a390a380a3a27387a154a180a1a371a031) = box27686_13_gram1029_run0 :=
  box27686_13_gram1029_run0_eq

def box27686_13_gram1029 : Tree 12 := .close 27 0x63b996b8b39898b6637575a3867153717621984096402130321084a721a76475617587a375a390a380a3a27387a154a180a1a371a031
private theorem box27686_13_gram1029_checked : box27686_13_gram1029.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1027_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1029_run (by decide +kernel)

def box27686_13_gram1027 : Tree 12 := .split 27 0x6490a9409540b7949671a0519731507340317621602191406175957487a375a39143a072a47164715471a37153714371973170317621 1 10 (148321177565173) box27686_13_gram1028 box27686_13_gram1029
private theorem box27686_13_gram1027_checked : box27686_13_gram1027.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1026_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1027_run box27686_13_gram1027_left_eq box27686_13_gram1027_right_eq box27686_13_gram1028_checked box27686_13_gram1029_checked

private def box27686_13_gram1030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1026_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596a375a398539543a37254a1867163715371a6217621a9402130321043a761759574a17487a375a385732173a073a07287a1a471a37153714371973170317621))).map Grid.toRows)
private def box27686_13_gram1030_run0 : Option (Grid 12) := box27686_13_gram1030_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1030_run0_eq : (box27686_13_gram1026_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596a375a398539543a37254a1867163715371a6217621a9402130321043a761759574a17487a375a385732173a073a07287a1a471a37153714371973170317621)) = box27686_13_gram1030_run0 := by decide +kernel

private def box27686_13_gram1030_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1030_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b66375))).map Grid.toRows)
private def box27686_13_gram1030_run32 : Option (Grid 12) := box27686_13_gram1030_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1030_run32_eq : (box27686_13_gram1030_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b66375)) = box27686_13_gram1030_run32 := by decide +kernel

private theorem box27686_13_gram1030_run : box27686_13_gram1026_right.bind (run row27686Orientation.signs 37 0x63b996b8b39898b6637596a375a398539543a37254a1867163715371a6217621a9402130321043a761759574a17487a375a385732173a073a07287a1a471a37153714371973170317621) = box27686_13_gram1030_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x63b996b8b39898b6637596a375a398539543a37254a1867163715371a6217621a9402130321043a761759574a17487a375a385732173a073a07287a1a471a37153714371973170317621 box27686_13_gram1030_run0_eq (box27686_13_gram1030_run32_eq)

def box27686_13_gram1030 : Tree 12 := .close 37 0x63b996b8b39898b6637596a375a398539543a37254a1867163715371a6217621a9402130321043a761759574a17487a375a385732173a073a07287a1a471a37153714371973170317621
private theorem box27686_13_gram1030_checked : box27686_13_gram1030.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1026_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1030_run (by decide +kernel)

def box27686_13_gram1026 : Tree 12 := .split 21 0x703221303210645121303210617575a3a273217391435371403176212130321043a787a375a32173a371 1 7 (-32215663721436) box27686_13_gram1027 box27686_13_gram1030
private theorem box27686_13_gram1026_checked : box27686_13_gram1026.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1025_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1026_run box27686_13_gram1026_left_eq box27686_13_gram1026_right_eq box27686_13_gram1027_checked box27686_13_gram1030_checked

private def box27686_13_gram1031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1025_right.bind (run row27686Orientation.signs 5 0x9740213043a7a3717031))).map Grid.toRows)
private def box27686_13_gram1031_run0 : Option (Grid 12) := box27686_13_gram1031_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1031_run0_eq : (box27686_13_gram1025_right.bind (run row27686Orientation.signs 5 0x9740213043a7a3717031)) = box27686_13_gram1031_run0 := by decide +kernel

private theorem box27686_13_gram1031_run : box27686_13_gram1025_right.bind (run row27686Orientation.signs 5 0x9740213043a7a3717031) = box27686_13_gram1031_run0 :=
  box27686_13_gram1031_run0_eq

private def box27686_13_gram1031_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1031_run0 0 0 1 7 (-32215663721436) false).map Grid.toRows)
private def box27686_13_gram1031_left : Option (Grid 12) := box27686_13_gram1031_leftRows.map Grid.ofRows
private theorem box27686_13_gram1031_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1031_run0 0 0 1 7 (-32215663721436) false = box27686_13_gram1031_left := by decide +kernel

private def box27686_13_gram1031_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1031_run0 0 0 1 7 (-32215663721436) true).map Grid.toRows)
private def box27686_13_gram1031_right : Option (Grid 12) := box27686_13_gram1031_rightRows.map Grid.ofRows
private theorem box27686_13_gram1031_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1031_run0 0 0 1 7 (-32215663721436) true = box27686_13_gram1031_right := by decide +kernel

private def box27686_13_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1031_left.bind (run row27686Orientation.signs 16 0xa372762132a0a2732173a372403132a0a273a0739143a072a371537143717031))).map Grid.toRows)
private def box27686_13_gram1032_run0 : Option (Grid 12) := box27686_13_gram1032_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1032_run0_eq : (box27686_13_gram1031_left.bind (run row27686Orientation.signs 16 0xa372762132a0a2732173a372403132a0a273a0739143a072a371537143717031)) = box27686_13_gram1032_run0 := by decide +kernel

private theorem box27686_13_gram1032_run : box27686_13_gram1031_left.bind (run row27686Orientation.signs 16 0xa372762132a0a2732173a372403132a0a273a0739143a072a371537143717031) = box27686_13_gram1032_run0 :=
  box27686_13_gram1032_run0_eq

private def box27686_13_gram1032_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1032_run0 0 0 1 10 (148321177565173) false).map Grid.toRows)
private def box27686_13_gram1032_left : Option (Grid 12) := box27686_13_gram1032_leftRows.map Grid.ofRows
private theorem box27686_13_gram1032_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1032_run0 0 0 1 10 (148321177565173) false = box27686_13_gram1032_left := by decide +kernel

private def box27686_13_gram1032_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1032_run0 0 0 1 10 (148321177565173) true).map Grid.toRows)
private def box27686_13_gram1032_right : Option (Grid 12) := box27686_13_gram1032_rightRows.map Grid.ofRows
private theorem box27686_13_gram1032_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1032_run0 0 0 1 10 (148321177565173) true = box27686_13_gram1032_right := by decide +kernel

private def box27686_13_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1032_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663757632967163718621984086b963b9b39884a721a798b6617587a3a2738273817321738073a372967186718261705197318621762132a09840914084a721a7617587a390a3a273827321738073a372a051762132a0a94087a3a27321735073a372a051705132a0a07350739753954354715371705161759574507387a175a1))).map Grid.toRows)
private def box27686_13_gram1033_run0 : Option (Grid 12) := box27686_13_gram1033_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1033_run0_eq : (box27686_13_gram1032_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663757632967163718621984086b963b9b39884a721a798b6617587a3a2738273817321738073a372967186718261705197318621762132a09840914084a721a7617587a390a3a273827321738073a372a051762132a0a94087a3a27321735073a372a051705132a0a07350739753954354715371705161759574507387a175a1)) = box27686_13_gram1033_run0 := by decide +kernel

private def box27686_13_gram1033_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1033_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663757632967163718621984086b963b9b39884a721a798b6617587a3a2738273817321738073a372967186718261705197318621762132a09840914084a721a7))).map Grid.toRows)
private def box27686_13_gram1033_run32 : Option (Grid 12) := box27686_13_gram1033_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1033_run32_eq : (box27686_13_gram1033_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663757632967163718621984086b963b9b39884a721a798b6617587a3a2738273817321738073a372967186718261705197318621762132a09840914084a721a7)) = box27686_13_gram1033_run32 := by decide +kernel

private def box27686_13_gram1033_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1033_run32.bind (run row27686Orientation.signs 4 0x63b996b8b39898b6))).map Grid.toRows)
private def box27686_13_gram1033_run64 : Option (Grid 12) := box27686_13_gram1033_run64Rows.map Grid.ofRows
private theorem box27686_13_gram1033_run64_eq : (box27686_13_gram1033_run32.bind (run row27686Orientation.signs 4 0x63b996b8b39898b6)) = box27686_13_gram1033_run64 := by decide +kernel

private theorem box27686_13_gram1033_run : box27686_13_gram1032_left.bind (run row27686Orientation.signs 68 0x63b996b8b39898b663757632967163718621984086b963b9b39884a721a798b6617587a3a2738273817321738073a372967186718261705197318621762132a09840914084a721a7617587a390a3a273827321738073a372a051762132a0a94087a3a27321735073a372a051705132a0a07350739753954354715371705161759574507387a175a1) = box27686_13_gram1033_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x63b996b8b39898b663757632967163718621984086b963b9b39884a721a798b6617587a3a2738273817321738073a372967186718261705197318621762132a09840914084a721a7617587a390a3a273827321738073a372a051762132a0a94087a3a27321735073a372a051705132a0a07350739753954354715371705161759574507387a175a1 box27686_13_gram1033_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x63b996b8b39898b663757632967163718621984086b963b9b39884a721a798b6617587a3a2738273817321738073a372967186718261705197318621762132a09840914084a721a7 box27686_13_gram1033_run32_eq (box27686_13_gram1033_run64_eq))

def box27686_13_gram1033 : Tree 12 := .close 68 0x63b996b8b39898b663757632967163718621984086b963b9b39884a721a798b6617587a3a2738273817321738073a372967186718261705197318621762132a09840914084a721a7617587a390a3a273827321738073a372a051762132a0a94087a3a27321735073a372a051705132a0a07350739753954354715371705161759574507387a175a1
private theorem box27686_13_gram1033_checked : box27686_13_gram1033.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1032_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1033_run (by decide +kernel)

private def box27686_13_gram1034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1032_right.bind (run row27686Orientation.signs 32 0x96b898b6867587a396a385a375a38573a372857163715371a6217621632132a0a94098402130321084a732a721a7617587a375a380a3a27387a180a1a371a031))).map Grid.toRows)
private def box27686_13_gram1034_run0 : Option (Grid 12) := box27686_13_gram1034_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1034_run0_eq : (box27686_13_gram1032_right.bind (run row27686Orientation.signs 32 0x96b898b6867587a396a385a375a38573a372857163715371a6217621632132a0a94098402130321084a732a721a7617587a375a380a3a27387a180a1a371a031)) = box27686_13_gram1034_run0 := by decide +kernel

private theorem box27686_13_gram1034_run : box27686_13_gram1032_right.bind (run row27686Orientation.signs 32 0x96b898b6867587a396a385a375a38573a372857163715371a6217621632132a0a94098402130321084a732a721a7617587a375a380a3a27387a180a1a371a031) = box27686_13_gram1034_run0 :=
  box27686_13_gram1034_run0_eq

def box27686_13_gram1034 : Tree 12 := .close 32 0x96b898b6867587a396a385a375a38573a372857163715371a6217621632132a0a94098402130321084a732a721a7617587a375a380a3a27387a180a1a371a031
private theorem box27686_13_gram1034_checked : box27686_13_gram1034.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1032_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1034_run (by decide +kernel)

def box27686_13_gram1032 : Tree 12 := .split 16 0xa372762132a0a2732173a372403132a0a273a0739143a072a371537143717031 1 10 (148321177565173) box27686_13_gram1033 box27686_13_gram1034
private theorem box27686_13_gram1032_checked : box27686_13_gram1032.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1031_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1032_run box27686_13_gram1032_left_eq box27686_13_gram1032_right_eq box27686_13_gram1033_checked box27686_13_gram1034_checked

private def box27686_13_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1031_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6637575a3a372867153715341762198402130321084a721a796756175957487a375a380a3a273807397539543a37287a154a1967153715341403176212130321043a721a761759574a17475a3a273a0735471a37153714371973170317621))).map Grid.toRows)
private def box27686_13_gram1035_run0 : Option (Grid 12) := box27686_13_gram1035_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1035_run0_eq : (box27686_13_gram1031_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6637575a3a372867153715341762198402130321084a721a796756175957487a375a380a3a273807397539543a37287a154a1967153715341403176212130321043a721a761759574a17475a3a273a0735471a37153714371973170317621)) = box27686_13_gram1035_run0 := by decide +kernel

private def box27686_13_gram1035_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1035_run0.bind (run row27686Orientation.signs 18 0x63b8b39898b6637575a3a372867153715341762198402130321084a721a7967561759574))).map Grid.toRows)
private def box27686_13_gram1035_run32 : Option (Grid 12) := box27686_13_gram1035_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1035_run32_eq : (box27686_13_gram1035_run0.bind (run row27686Orientation.signs 18 0x63b8b39898b6637575a3a372867153715341762198402130321084a721a7967561759574)) = box27686_13_gram1035_run32 := by decide +kernel

private theorem box27686_13_gram1035_run : box27686_13_gram1031_right.bind (run row27686Orientation.signs 50 0x63b8b39898b6637575a3a372867153715341762198402130321084a721a796756175957487a375a380a3a273807397539543a37287a154a1967153715341403176212130321043a721a761759574a17475a3a273a0735471a37153714371973170317621) = box27686_13_gram1035_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x63b8b39898b6637575a3a372867153715341762198402130321084a721a796756175957487a375a380a3a273807397539543a37287a154a1967153715341403176212130321043a721a761759574a17475a3a273a0735471a37153714371973170317621 box27686_13_gram1035_run0_eq (box27686_13_gram1035_run32_eq)

def box27686_13_gram1035 : Tree 12 := .close 50 0x63b8b39898b6637575a3a372867153715341762198402130321084a721a796756175957487a375a380a3a273807397539543a37287a154a1967153715341403176212130321043a721a761759574a17475a3a273a0735471a37153714371973170317621
private theorem box27686_13_gram1035_checked : box27686_13_gram1035.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1031_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1035_run (by decide +kernel)

def box27686_13_gram1031 : Tree 12 := .split 5 0x9740213043a7a3717031 1 7 (-32215663721436) box27686_13_gram1032 box27686_13_gram1035
private theorem box27686_13_gram1031_checked : box27686_13_gram1031.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1025_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1031_run box27686_13_gram1031_left_eq box27686_13_gram1031_right_eq box27686_13_gram1032_checked box27686_13_gram1035_checked

def box27686_13_gram1025 : Tree 12 := .split 9 0x61a5a653765363525371527375a154a1a471 3 7 (50635630354203) box27686_13_gram1026 box27686_13_gram1031
private theorem box27686_13_gram1025_checked : box27686_13_gram1025.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1011_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1025_run box27686_13_gram1025_left_eq box27686_13_gram1025_right_eq box27686_13_gram1026_checked box27686_13_gram1031_checked

def box27686_13_gram1011 : Tree 12 := .split 14 0x321063722130321021739230213032102173537121303210217375a1 1 10 (136710626180799) box27686_13_gram1012 box27686_13_gram1025
theorem box27686_13_gram1011_checked : box27686_13_gram1011.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram981_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1011_run box27686_13_gram1011_left_eq box27686_13_gram1011_right_eq box27686_13_gram1012_checked box27686_13_gram1025_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
