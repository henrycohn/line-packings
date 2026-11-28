module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box06.Bounds

/-! # Gram checks for row 23791 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23791_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram0_right.bind (run row23791Orientation.signs 4 0x2130321021303210))).map Grid.toRows)
private def box23791_6_gram20_run0 : Option (Grid 12) := box23791_6_gram20_run0Rows.map Grid.ofRows
private theorem box23791_6_gram20_run0_eq : (box23791_6_gram0_right.bind (run row23791Orientation.signs 4 0x2130321021303210)) = box23791_6_gram20_run0 := by decide +kernel

private theorem box23791_6_gram20_run : box23791_6_gram0_right.bind (run row23791Orientation.signs 4 0x2130321021303210) = box23791_6_gram20_run0 :=
  box23791_6_gram20_run0_eq

private def box23791_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_6_gram20_run0 0 0 0 7 (162989985426645) false).map Grid.toRows)
private def box23791_6_gram20_left : Option (Grid 12) := box23791_6_gram20_leftRows.map Grid.ofRows
private theorem box23791_6_gram20_left_eq : splitChild? row23791Orientation.signs box23791_6_gram20_run0 0 0 0 7 (162989985426645) false = box23791_6_gram20_left := by decide +kernel

private def box23791_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_6_gram20_run0 0 0 0 7 (162989985426645) true).map Grid.toRows)
private def box23791_6_gram20_right : Option (Grid 12) := box23791_6_gram20_rightRows.map Grid.ofRows
private theorem box23791_6_gram20_right_eq : splitChild? row23791Orientation.signs box23791_6_gram20_run0 0 0 0 7 (162989985426645) true = box23791_6_gram20_right := by decide +kernel

private theorem box23791_6_gram21_run : box23791_6_gram20_left.bind (run row23791Orientation.signs 0 0x0) = box23791_6_gram20_left :=
  run_from_zero row23791Orientation.signs 0 box23791_6_gram20_left

private def box23791_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_6_gram20_left 0 0 1 2 (82171175363008) false).map Grid.toRows)
private def box23791_6_gram21_left : Option (Grid 12) := box23791_6_gram21_leftRows.map Grid.ofRows
private theorem box23791_6_gram21_left_eq : splitChild? row23791Orientation.signs box23791_6_gram20_left 0 0 1 2 (82171175363008) false = box23791_6_gram21_left := by decide +kernel

private def box23791_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_6_gram20_left 0 0 1 2 (82171175363008) true).map Grid.toRows)
private def box23791_6_gram21_right : Option (Grid 12) := box23791_6_gram21_rightRows.map Grid.ofRows
private theorem box23791_6_gram21_right_eq : splitChild? row23791Orientation.signs box23791_6_gram20_left 0 0 1 2 (82171175363008) true = box23791_6_gram21_right := by decide +kernel

private def box23791_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram21_left.bind (run row23791Orientation.signs 27 0x826181326481826181328261b18481328261321061528132826121603210605250212160605281327681826150217120612042103210))).map Grid.toRows)
private def box23791_6_gram22_run0 : Option (Grid 12) := box23791_6_gram22_run0Rows.map Grid.ofRows
private theorem box23791_6_gram22_run0_eq : (box23791_6_gram21_left.bind (run row23791Orientation.signs 27 0x826181326481826181328261b18481328261321061528132826121603210605250212160605281327681826150217120612042103210)) = box23791_6_gram22_run0 := by decide +kernel

private theorem box23791_6_gram22_run : box23791_6_gram21_left.bind (run row23791Orientation.signs 27 0x826181326481826181328261b18481328261321061528132826121603210605250212160605281327681826150217120612042103210) = box23791_6_gram22_run0 :=
  box23791_6_gram22_run0_eq

private def box23791_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_6_gram22_run0 0 0 0 7 (141298010896446) false).map Grid.toRows)
private def box23791_6_gram22_left : Option (Grid 12) := box23791_6_gram22_leftRows.map Grid.ofRows
private theorem box23791_6_gram22_left_eq : splitChild? row23791Orientation.signs box23791_6_gram22_run0 0 0 0 7 (141298010896446) false = box23791_6_gram22_left := by decide +kernel

private def box23791_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_6_gram22_run0 0 0 0 7 (141298010896446) true).map Grid.toRows)
private def box23791_6_gram22_right : Option (Grid 12) := box23791_6_gram22_rightRows.map Grid.ofRows
private theorem box23791_6_gram22_right_eq : splitChild? row23791Orientation.signs box23791_6_gram22_run0 0 0 0 7 (141298010896446) true = box23791_6_gram22_right := by decide +kernel

private def box23791_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram22_left.bind (run row23791Orientation.signs 7 0xb287873287617351762073207120))).map Grid.toRows)
private def box23791_6_gram23_run0 : Option (Grid 12) := box23791_6_gram23_run0Rows.map Grid.ofRows
private theorem box23791_6_gram23_run0_eq : (box23791_6_gram22_left.bind (run row23791Orientation.signs 7 0xb287873287617351762073207120)) = box23791_6_gram23_run0 := by decide +kernel

private theorem box23791_6_gram23_run : box23791_6_gram22_left.bind (run row23791Orientation.signs 7 0xb287873287617351762073207120) = box23791_6_gram23_run0 :=
  box23791_6_gram23_run0_eq

private def box23791_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_6_gram23_run0 0 0 1 2 (68622284221904) false).map Grid.toRows)
private def box23791_6_gram23_left : Option (Grid 12) := box23791_6_gram23_leftRows.map Grid.ofRows
private theorem box23791_6_gram23_left_eq : splitChild? row23791Orientation.signs box23791_6_gram23_run0 0 0 1 2 (68622284221904) false = box23791_6_gram23_left := by decide +kernel

private def box23791_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_6_gram23_run0 0 0 1 2 (68622284221904) true).map Grid.toRows)
private def box23791_6_gram23_right : Option (Grid 12) := box23791_6_gram23_rightRows.map Grid.ofRows
private theorem box23791_6_gram23_right_eq : splitChild? row23791Orientation.signs box23791_6_gram23_run0 0 0 1 2 (68622284221904) true = box23791_6_gram23_right := by decide +kernel

private def box23791_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram23_left.bind (run row23791Orientation.signs 24 0xb182b1728132b281b27182617160216071b4b184b182605284328132b271746182613251762164215021712061204210))).map Grid.toRows)
private def box23791_6_gram24_run0 : Option (Grid 12) := box23791_6_gram24_run0Rows.map Grid.ofRows
private theorem box23791_6_gram24_run0_eq : (box23791_6_gram23_left.bind (run row23791Orientation.signs 24 0xb182b1728132b281b27182617160216071b4b184b182605284328132b271746182613251762164215021712061204210)) = box23791_6_gram24_run0 := by decide +kernel

private theorem box23791_6_gram24_run : box23791_6_gram23_left.bind (run row23791Orientation.signs 24 0xb182b1728132b281b27182617160216071b4b184b182605284328132b271746182613251762164215021712061204210) = box23791_6_gram24_run0 :=
  box23791_6_gram24_run0_eq

def box23791_6_gram24 : Tree 12 := .close 24 0xb182b1728132b281b27182617160216071b4b184b182605284328132b271746182613251762164215021712061204210
private theorem box23791_6_gram24_checked : box23791_6_gram24.checkToFrom row23791Orientation.signs (fun _ => false) box23791_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box23791_6_gram24_run (by decide +kernel)

private def box23791_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram23_right.bind (run row23791Orientation.signs 32 0x84b242b142818471b27187618261745142317621761071b4b18443b2b382b182813284b1548182617451746042b7b184b273b382b182853281325481826184216421b273b3826152605285327532813282617321502171203210))).map Grid.toRows)
private def box23791_6_gram25_run0 : Option (Grid 12) := box23791_6_gram25_run0Rows.map Grid.ofRows
private theorem box23791_6_gram25_run0_eq : (box23791_6_gram23_right.bind (run row23791Orientation.signs 32 0x84b242b142818471b27187618261745142317621761071b4b18443b2b382b182813284b1548182617451746042b7b184b273b382b182853281325481826184216421b273b3826152605285327532813282617321502171203210)) = box23791_6_gram25_run0 := by decide +kernel

private def box23791_6_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram25_run0.bind (run row23791Orientation.signs 13 0x84b242b142818471b27187618261745142317621761071b4b184))).map Grid.toRows)
private def box23791_6_gram25_run32 : Option (Grid 12) := box23791_6_gram25_run32Rows.map Grid.ofRows
private theorem box23791_6_gram25_run32_eq : (box23791_6_gram25_run0.bind (run row23791Orientation.signs 13 0x84b242b142818471b27187618261745142317621761071b4b184)) = box23791_6_gram25_run32 := by decide +kernel

private theorem box23791_6_gram25_run : box23791_6_gram23_right.bind (run row23791Orientation.signs 45 0x84b242b142818471b27187618261745142317621761071b4b18443b2b382b182813284b1548182617451746042b7b184b273b382b182853281325481826184216421b273b3826152605285327532813282617321502171203210) = box23791_6_gram25_run32 :=
  run_from_eq row23791Orientation.signs 32 13 0x84b242b142818471b27187618261745142317621761071b4b18443b2b382b182813284b1548182617451746042b7b184b273b382b182853281325481826184216421b273b3826152605285327532813282617321502171203210 box23791_6_gram25_run0_eq (box23791_6_gram25_run32_eq)

def box23791_6_gram25 : Tree 12 := .close 45 0x84b242b142818471b27187618261745142317621761071b4b18443b2b382b182813284b1548182617451746042b7b184b273b382b182853281325481826184216421b273b3826152605285327532813282617321502171203210
private theorem box23791_6_gram25_checked : box23791_6_gram25.checkToFrom row23791Orientation.signs (fun _ => false) box23791_6_gram23_right = true :=
  Tree.checkToFrom_close_eq box23791_6_gram25_run (by decide +kernel)

def box23791_6_gram23 : Tree 12 := .split 7 0xb287873287617351762073207120 1 2 (68622284221904) box23791_6_gram24 box23791_6_gram25
private theorem box23791_6_gram23_checked : box23791_6_gram23.checkToFrom row23791Orientation.signs (fun _ => false) box23791_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box23791_6_gram23_run box23791_6_gram23_left_eq box23791_6_gram23_right_eq box23791_6_gram24_checked box23791_6_gram25_checked

private def box23791_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram22_right.bind (run row23791Orientation.signs 24 0x42b7b184b18284b1b273b382b273b382b182b273b382b273b382b273b382b27173517160b28787217621716076207320))).map Grid.toRows)
private def box23791_6_gram26_run0 : Option (Grid 12) := box23791_6_gram26_run0Rows.map Grid.ofRows
private theorem box23791_6_gram26_run0_eq : (box23791_6_gram22_right.bind (run row23791Orientation.signs 24 0x42b7b184b18284b1b273b382b273b382b182b273b382b273b382b273b382b27173517160b28787217621716076207320)) = box23791_6_gram26_run0 := by decide +kernel

private theorem box23791_6_gram26_run : box23791_6_gram22_right.bind (run row23791Orientation.signs 24 0x42b7b184b18284b1b273b382b273b382b182b273b382b273b382b273b382b27173517160b28787217621716076207320) = box23791_6_gram26_run0 :=
  box23791_6_gram26_run0_eq

private def box23791_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_6_gram26_run0 0 0 1 2 (68622284221904) false).map Grid.toRows)
private def box23791_6_gram26_left : Option (Grid 12) := box23791_6_gram26_leftRows.map Grid.ofRows
private theorem box23791_6_gram26_left_eq : splitChild? row23791Orientation.signs box23791_6_gram26_run0 0 0 1 2 (68622284221904) false = box23791_6_gram26_left := by decide +kernel

private def box23791_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_6_gram26_run0 0 0 1 2 (68622284221904) true).map Grid.toRows)
private def box23791_6_gram26_right : Option (Grid 12) := box23791_6_gram26_rightRows.map Grid.ofRows
private theorem box23791_6_gram26_right_eq : splitChild? row23791Orientation.signs box23791_6_gram26_run0 0 0 1 2 (68622284221904) true = box23791_6_gram26_right := by decide +kernel

private def box23791_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram26_left.bind (run row23791Orientation.signs 21 0xb681b6717621716071b4b184215384b2b182813284b1b271746182613251762164215321712061204210))).map Grid.toRows)
private def box23791_6_gram27_run0 : Option (Grid 12) := box23791_6_gram27_run0Rows.map Grid.ofRows
private theorem box23791_6_gram27_run0_eq : (box23791_6_gram26_left.bind (run row23791Orientation.signs 21 0xb681b6717621716071b4b184215384b2b182813284b1b271746182613251762164215321712061204210)) = box23791_6_gram27_run0 := by decide +kernel

private theorem box23791_6_gram27_run : box23791_6_gram26_left.bind (run row23791Orientation.signs 21 0xb681b6717621716071b4b184215384b2b182813284b1b271746182613251762164215321712061204210) = box23791_6_gram27_run0 :=
  box23791_6_gram27_run0_eq

def box23791_6_gram27 : Tree 12 := .close 21 0xb681b6717621716071b4b184215384b2b182813284b1b271746182613251762164215321712061204210
private theorem box23791_6_gram27_checked : box23791_6_gram27.checkToFrom row23791Orientation.signs (fun _ => false) box23791_6_gram26_left = true :=
  Tree.checkToFrom_close_eq box23791_6_gram27_run (by decide +kernel)

private def box23791_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram26_right.bind (run row23791Orientation.signs 23 0xb172b281b271826171b4b18484b2b182813282617460641042b7b273b38261528132b27182617621732171203210))).map Grid.toRows)
private def box23791_6_gram28_run0 : Option (Grid 12) := box23791_6_gram28_run0Rows.map Grid.ofRows
private theorem box23791_6_gram28_run0_eq : (box23791_6_gram26_right.bind (run row23791Orientation.signs 23 0xb172b281b271826171b4b18484b2b182813282617460641042b7b273b38261528132b27182617621732171203210)) = box23791_6_gram28_run0 := by decide +kernel

private theorem box23791_6_gram28_run : box23791_6_gram26_right.bind (run row23791Orientation.signs 23 0xb172b281b271826171b4b18484b2b182813282617460641042b7b273b38261528132b27182617621732171203210) = box23791_6_gram28_run0 :=
  box23791_6_gram28_run0_eq

def box23791_6_gram28 : Tree 12 := .close 23 0xb172b281b271826171b4b18484b2b182813282617460641042b7b273b38261528132b27182617621732171203210
private theorem box23791_6_gram28_checked : box23791_6_gram28.checkToFrom row23791Orientation.signs (fun _ => false) box23791_6_gram26_right = true :=
  Tree.checkToFrom_close_eq box23791_6_gram28_run (by decide +kernel)

def box23791_6_gram26 : Tree 12 := .split 24 0x42b7b184b18284b1b273b382b273b382b182b273b382b273b382b273b382b27173517160b28787217621716076207320 1 2 (68622284221904) box23791_6_gram27 box23791_6_gram28
private theorem box23791_6_gram26_checked : box23791_6_gram26.checkToFrom row23791Orientation.signs (fun _ => false) box23791_6_gram22_right = true :=
  Tree.checkToFrom_split_eq box23791_6_gram26_run box23791_6_gram26_left_eq box23791_6_gram26_right_eq box23791_6_gram27_checked box23791_6_gram28_checked

def box23791_6_gram22 : Tree 12 := .split 27 0x826181326481826181328261b18481328261321061528132826121603210605250212160605281327681826150217120612042103210 0 7 (141298010896446) box23791_6_gram23 box23791_6_gram26
private theorem box23791_6_gram22_checked : box23791_6_gram22.checkToFrom row23791Orientation.signs (fun _ => false) box23791_6_gram21_left = true :=
  Tree.checkToFrom_split_eq box23791_6_gram22_run box23791_6_gram22_left_eq box23791_6_gram22_right_eq box23791_6_gram23_checked box23791_6_gram26_checked

private def box23791_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram21_right.bind (run row23791Orientation.signs 32 0x764074a994a797a49753753274816481876140619431762171b4b18484b243b2b382b1829162648142816490948074809283b273986387b284b2b38284b142818261806142519231b184b273b382b182916263526152605284328132803264815481826142519283b273b38292317321532150212130712032109186b2739863b382635261528732853281325481826173219160213071203210b287615260528732853281328261872173215321502121307120321061528132213073203210))).map Grid.toRows)
private def box23791_6_gram29_run0 : Option (Grid 12) := box23791_6_gram29_run0Rows.map Grid.ofRows
private theorem box23791_6_gram29_run0_eq : (box23791_6_gram21_right.bind (run row23791Orientation.signs 32 0x764074a994a797a49753753274816481876140619431762171b4b18484b243b2b382b1829162648142816490948074809283b273986387b284b2b38284b142818261806142519231b184b273b382b182916263526152605284328132803264815481826142519283b273b38292317321532150212130712032109186b2739863b382635261528732853281325481826173219160213071203210b287615260528732853281328261872173215321502121307120321061528132213073203210)) = box23791_6_gram29_run0 := by decide +kernel

private def box23791_6_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram29_run0.bind (run row23791Orientation.signs 32 0x764074a994a797a49753753274816481876140619431762171b4b18484b243b2b382b1829162648142816490948074809283b273986387b284b2b38284b142818261806142519231b184b273b382b182916263526152605284328132803264815481826142519283b273b38292317321532150212130712032109186b2739863))).map Grid.toRows)
private def box23791_6_gram29_run32 : Option (Grid 12) := box23791_6_gram29_run32Rows.map Grid.ofRows
private theorem box23791_6_gram29_run32_eq : (box23791_6_gram29_run0.bind (run row23791Orientation.signs 32 0x764074a994a797a49753753274816481876140619431762171b4b18484b243b2b382b1829162648142816490948074809283b273986387b284b2b38284b142818261806142519231b184b273b382b182916263526152605284328132803264815481826142519283b273b38292317321532150212130712032109186b2739863)) = box23791_6_gram29_run32 := by decide +kernel

private def box23791_6_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram29_run32.bind (run row23791Orientation.signs 32 0x764074a994a797a49753753274816481876140619431762171b4b18484b243b2b382b1829162648142816490948074809283b273986387b284b2b38284b14281))).map Grid.toRows)
private def box23791_6_gram29_run64 : Option (Grid 12) := box23791_6_gram29_run64Rows.map Grid.ofRows
private theorem box23791_6_gram29_run64_eq : (box23791_6_gram29_run32.bind (run row23791Orientation.signs 32 0x764074a994a797a49753753274816481876140619431762171b4b18484b243b2b382b1829162648142816490948074809283b273986387b284b2b38284b14281)) = box23791_6_gram29_run64 := by decide +kernel

private theorem box23791_6_gram29_run : box23791_6_gram21_right.bind (run row23791Orientation.signs 96 0x764074a994a797a49753753274816481876140619431762171b4b18484b243b2b382b1829162648142816490948074809283b273986387b284b2b38284b142818261806142519231b184b273b382b182916263526152605284328132803264815481826142519283b273b38292317321532150212130712032109186b2739863b382635261528732853281325481826173219160213071203210b287615260528732853281328261872173215321502121307120321061528132213073203210) = box23791_6_gram29_run64 :=
  run_from_eq row23791Orientation.signs 32 64 0x764074a994a797a49753753274816481876140619431762171b4b18484b243b2b382b1829162648142816490948074809283b273986387b284b2b38284b142818261806142519231b184b273b382b182916263526152605284328132803264815481826142519283b273b38292317321532150212130712032109186b2739863b382635261528732853281325481826173219160213071203210b287615260528732853281328261872173215321502121307120321061528132213073203210 box23791_6_gram29_run0_eq (run_from_eq row23791Orientation.signs 32 32 0x764074a994a797a49753753274816481876140619431762171b4b18484b243b2b382b1829162648142816490948074809283b273986387b284b2b38284b142818261806142519231b184b273b382b182916263526152605284328132803264815481826142519283b273b38292317321532150212130712032109186b2739863 box23791_6_gram29_run32_eq (box23791_6_gram29_run64_eq))

def box23791_6_gram29 : Tree 12 := .close 96 0x764074a994a797a49753753274816481876140619431762171b4b18484b243b2b382b1829162648142816490948074809283b273986387b284b2b38284b142818261806142519231b184b273b382b182916263526152605284328132803264815481826142519283b273b38292317321532150212130712032109186b2739863b382635261528732853281325481826173219160213071203210b287615260528732853281328261872173215321502121307120321061528132213073203210
private theorem box23791_6_gram29_checked : box23791_6_gram29.checkToFrom row23791Orientation.signs (fun _ => false) box23791_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box23791_6_gram29_run (by decide +kernel)

def box23791_6_gram21 : Tree 12 := .split 0 0x0 1 2 (82171175363008) box23791_6_gram22 box23791_6_gram29
private theorem box23791_6_gram21_checked : box23791_6_gram21.checkToFrom row23791Orientation.signs (fun _ => false) box23791_6_gram20_left = true :=
  Tree.checkToFrom_split_eq box23791_6_gram21_run box23791_6_gram21_left_eq box23791_6_gram21_right_eq box23791_6_gram22_checked box23791_6_gram29_checked

private theorem box23791_6_gram30_run : box23791_6_gram20_right.bind (run row23791Orientation.signs 0 0x0) = box23791_6_gram20_right :=
  run_from_zero row23791Orientation.signs 0 box23791_6_gram20_right

private def box23791_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_6_gram20_right 0 0 1 2 (82171175363008) false).map Grid.toRows)
private def box23791_6_gram30_left : Option (Grid 12) := box23791_6_gram30_leftRows.map Grid.ofRows
private theorem box23791_6_gram30_left_eq : splitChild? row23791Orientation.signs box23791_6_gram20_right 0 0 1 2 (82171175363008) false = box23791_6_gram30_left := by decide +kernel

private def box23791_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_6_gram20_right 0 0 1 2 (82171175363008) true).map Grid.toRows)
private def box23791_6_gram30_right : Option (Grid 12) := box23791_6_gram30_rightRows.map Grid.ofRows
private theorem box23791_6_gram30_right_eq : splitChild? row23791Orientation.signs box23791_6_gram20_right 0 0 1 2 (82171175363008) true = box23791_6_gram30_right := by decide +kernel

private def box23791_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram30_left.bind (run row23791Orientation.signs 32 0xb287826180618132826181328261b1849283843281328032826176219260716021603210986363526152605281328261923176215021916071602160631032106152605281328261762150212160605250217120612042103210))).map Grid.toRows)
private def box23791_6_gram31_run0 : Option (Grid 12) := box23791_6_gram31_run0Rows.map Grid.ofRows
private theorem box23791_6_gram31_run0_eq : (box23791_6_gram30_left.bind (run row23791Orientation.signs 32 0xb287826180618132826181328261b1849283843281328032826176219260716021603210986363526152605281328261923176215021916071602160631032106152605281328261762150212160605250217120612042103210)) = box23791_6_gram31_run0 := by decide +kernel

private def box23791_6_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram31_run0.bind (run row23791Orientation.signs 13 0xb287826180618132826181328261b18492838432813280328261))).map Grid.toRows)
private def box23791_6_gram31_run32 : Option (Grid 12) := box23791_6_gram31_run32Rows.map Grid.ofRows
private theorem box23791_6_gram31_run32_eq : (box23791_6_gram31_run0.bind (run row23791Orientation.signs 13 0xb287826180618132826181328261b18492838432813280328261)) = box23791_6_gram31_run32 := by decide +kernel

private theorem box23791_6_gram31_run : box23791_6_gram30_left.bind (run row23791Orientation.signs 45 0xb287826180618132826181328261b1849283843281328032826176219260716021603210986363526152605281328261923176215021916071602160631032106152605281328261762150212160605250217120612042103210) = box23791_6_gram31_run32 :=
  run_from_eq row23791Orientation.signs 32 13 0xb287826180618132826181328261b1849283843281328032826176219260716021603210986363526152605281328261923176215021916071602160631032106152605281328261762150212160605250217120612042103210 box23791_6_gram31_run0_eq (box23791_6_gram31_run32_eq)

private def box23791_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_6_gram31_run32 0 0 0 7 (184681959956844) false).map Grid.toRows)
private def box23791_6_gram31_left : Option (Grid 12) := box23791_6_gram31_leftRows.map Grid.ofRows
private theorem box23791_6_gram31_left_eq : splitChild? row23791Orientation.signs box23791_6_gram31_run32 0 0 0 7 (184681959956844) false = box23791_6_gram31_left := by decide +kernel

private def box23791_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_6_gram31_run32 0 0 0 7 (184681959956844) true).map Grid.toRows)
private def box23791_6_gram31_right : Option (Grid 12) := box23791_6_gram31_rightRows.map Grid.ofRows
private theorem box23791_6_gram31_right_eq : splitChild? row23791Orientation.signs box23791_6_gram31_run32 0 0 0 7 (184681959956844) true = box23791_6_gram31_right := by decide +kernel

private def box23791_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram31_left.bind (run row23791Orientation.signs 32 0x724074a994a742a7a29697a4a6746481428174614061649097609460716074a994a797a484b264814281b271406176216490976094607460716042b794a797a4b18484b2b18264814281b27140617621649097609460746042b7b18484b2b18264814281b2716490948042b7b18484b2b18264814281b271716042b7b18484b2b18284b1b2717621716042b7b184b18284b1b27176217160b182b27176217160))).map Grid.toRows)
private def box23791_6_gram32_run0 : Option (Grid 12) := box23791_6_gram32_run0Rows.map Grid.ofRows
private theorem box23791_6_gram32_run0_eq : (box23791_6_gram31_left.bind (run row23791Orientation.signs 32 0x724074a994a742a7a29697a4a6746481428174614061649097609460716074a994a797a484b264814281b271406176216490976094607460716042b794a797a4b18484b2b18264814281b27140617621649097609460746042b7b18484b2b18264814281b2716490948042b7b18484b2b18264814281b271716042b7b18484b2b18284b1b2717621716042b7b184b18284b1b27176217160b182b27176217160)) = box23791_6_gram32_run0 := by decide +kernel

private def box23791_6_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram32_run0.bind (run row23791Orientation.signs 32 0x724074a994a742a7a29697a4a6746481428174614061649097609460716074a994a797a484b264814281b271406176216490976094607460716042b794a797a4b18484b2b18264814281b27140617621649097609460746042b7b18484b2b182))).map Grid.toRows)
private def box23791_6_gram32_run32 : Option (Grid 12) := box23791_6_gram32_run32Rows.map Grid.ofRows
private theorem box23791_6_gram32_run32_eq : (box23791_6_gram32_run0.bind (run row23791Orientation.signs 32 0x724074a994a742a7a29697a4a6746481428174614061649097609460716074a994a797a484b264814281b271406176216490976094607460716042b794a797a4b18484b2b18264814281b27140617621649097609460746042b7b18484b2b182)) = box23791_6_gram32_run32 := by decide +kernel

private def box23791_6_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram32_run32.bind (run row23791Orientation.signs 16 0x724074a994a742a7a29697a4a6746481428174614061649097609460716074a9))).map Grid.toRows)
private def box23791_6_gram32_run64 : Option (Grid 12) := box23791_6_gram32_run64Rows.map Grid.ofRows
private theorem box23791_6_gram32_run64_eq : (box23791_6_gram32_run32.bind (run row23791Orientation.signs 16 0x724074a994a742a7a29697a4a6746481428174614061649097609460716074a9)) = box23791_6_gram32_run64 := by decide +kernel

private theorem box23791_6_gram32_run : box23791_6_gram31_left.bind (run row23791Orientation.signs 80 0x724074a994a742a7a29697a4a6746481428174614061649097609460716074a994a797a484b264814281b271406176216490976094607460716042b794a797a4b18484b2b18264814281b27140617621649097609460746042b7b18484b2b18264814281b2716490948042b7b18484b2b18264814281b271716042b7b18484b2b18284b1b2717621716042b7b184b18284b1b27176217160b182b27176217160) = box23791_6_gram32_run64 :=
  run_from_eq row23791Orientation.signs 32 48 0x724074a994a742a7a29697a4a6746481428174614061649097609460716074a994a797a484b264814281b271406176216490976094607460716042b794a797a4b18484b2b18264814281b27140617621649097609460746042b7b18484b2b18264814281b2716490948042b7b18484b2b18264814281b271716042b7b18484b2b18284b1b2717621716042b7b184b18284b1b27176217160b182b27176217160 box23791_6_gram32_run0_eq (run_from_eq row23791Orientation.signs 32 16 0x724074a994a742a7a29697a4a6746481428174614061649097609460716074a994a797a484b264814281b271406176216490976094607460716042b794a797a4b18484b2b18264814281b27140617621649097609460746042b7b18484b2b182 box23791_6_gram32_run32_eq (box23791_6_gram32_run64_eq))

def box23791_6_gram32 : Tree 12 := .close 80 0x724074a994a742a7a29697a4a6746481428174614061649097609460716074a994a797a484b264814281b271406176216490976094607460716042b794a797a4b18484b2b18264814281b27140617621649097609460746042b7b18484b2b18264814281b2716490948042b7b18484b2b18264814281b271716042b7b18484b2b18284b1b2717621716042b7b184b18284b1b27176217160b182b27176217160
private theorem box23791_6_gram32_checked : box23791_6_gram32.checkToFrom row23791Orientation.signs (fun _ => false) box23791_6_gram31_left = true :=
  Tree.checkToFrom_close_eq box23791_6_gram32_run (by decide +kernel)

private def box23791_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram31_right.bind (run row23791Orientation.signs 32 0xb072b28182b7b287b087b18487b284b28132872182b742b7b28787b2813284b1b2718721716082b7b187813287618261b06176217160617587b2b27176217160))).map Grid.toRows)
private def box23791_6_gram33_run0 : Option (Grid 12) := box23791_6_gram33_run0Rows.map Grid.ofRows
private theorem box23791_6_gram33_run0_eq : (box23791_6_gram31_right.bind (run row23791Orientation.signs 32 0xb072b28182b7b287b087b18487b284b28132872182b742b7b28787b2813284b1b2718721716082b7b187813287618261b06176217160617587b2b27176217160)) = box23791_6_gram33_run0 := by decide +kernel

private theorem box23791_6_gram33_run : box23791_6_gram31_right.bind (run row23791Orientation.signs 32 0xb072b28182b7b287b087b18487b284b28132872182b742b7b28787b2813284b1b2718721716082b7b187813287618261b06176217160617587b2b27176217160) = box23791_6_gram33_run0 :=
  box23791_6_gram33_run0_eq

def box23791_6_gram33 : Tree 12 := .close 32 0xb072b28182b7b287b087b18487b284b28132872182b742b7b28787b2813284b1b2718721716082b7b187813287618261b06176217160617587b2b27176217160
private theorem box23791_6_gram33_checked : box23791_6_gram33.checkToFrom row23791Orientation.signs (fun _ => false) box23791_6_gram31_right = true :=
  Tree.checkToFrom_close_eq box23791_6_gram33_run (by decide +kernel)

def box23791_6_gram31 : Tree 12 := .split 45 0xb287826180618132826181328261b1849283843281328032826176219260716021603210986363526152605281328261923176215021916071602160631032106152605281328261762150212160605250217120612042103210 0 7 (184681959956844) box23791_6_gram32 box23791_6_gram33
private theorem box23791_6_gram31_checked : box23791_6_gram31.checkToFrom row23791Orientation.signs (fun _ => false) box23791_6_gram30_left = true :=
  Tree.checkToFrom_split_eq box23791_6_gram31_run box23791_6_gram31_left_eq box23791_6_gram31_right_eq box23791_6_gram32_checked box23791_6_gram33_checked

private def box23791_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram30_right.bind (run row23791Orientation.signs 32 0x764074a994a797a4975373827532648174614061762164909460321071b4b18487b284b27382b1826481428174614061762164909460b27387b284b2b38273826481428182614061b27387b284b2b382738264814281b27387b284b2b3827382813284b1b27387b2b382b18242818261b273b38261526052813282614251732153215021213071203210b184b273b38261528132548182617321213071203210b273b38261528532813282617321213071203210b287615287328132872173212130732071203210))).map Grid.toRows)
private def box23791_6_gram34_run0 : Option (Grid 12) := box23791_6_gram34_run0Rows.map Grid.ofRows
private theorem box23791_6_gram34_run0_eq : (box23791_6_gram30_right.bind (run row23791Orientation.signs 32 0x764074a994a797a4975373827532648174614061762164909460321071b4b18487b284b27382b1826481428174614061762164909460b27387b284b2b38273826481428182614061b27387b284b2b382738264814281b27387b284b2b3827382813284b1b27387b2b382b18242818261b273b38261526052813282614251732153215021213071203210b184b273b38261528132548182617321213071203210b273b38261528532813282617321213071203210b287615287328132872173212130732071203210)) = box23791_6_gram34_run0 := by decide +kernel

private def box23791_6_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram34_run0.bind (run row23791Orientation.signs 32 0x764074a994a797a4975373827532648174614061762164909460321071b4b18487b284b27382b1826481428174614061762164909460b27387b284b2b38273826481428182614061b27387b284b2b382738264814281b27387b284b2b3827382813284b1b27387b2b382b18242818261b273b3826152605281328261425173215321502121307120))).map Grid.toRows)
private def box23791_6_gram34_run32 : Option (Grid 12) := box23791_6_gram34_run32Rows.map Grid.ofRows
private theorem box23791_6_gram34_run32_eq : (box23791_6_gram34_run0.bind (run row23791Orientation.signs 32 0x764074a994a797a4975373827532648174614061762164909460321071b4b18487b284b27382b1826481428174614061762164909460b27387b284b2b38273826481428182614061b27387b284b2b382738264814281b27387b284b2b3827382813284b1b27387b2b382b18242818261b273b3826152605281328261425173215321502121307120)) = box23791_6_gram34_run32 := by decide +kernel

private def box23791_6_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram34_run32.bind (run row23791Orientation.signs 32 0x764074a994a797a4975373827532648174614061762164909460321071b4b18487b284b27382b1826481428174614061762164909460b27387b284b2b38273826481428182614061))).map Grid.toRows)
private def box23791_6_gram34_run64 : Option (Grid 12) := box23791_6_gram34_run64Rows.map Grid.ofRows
private theorem box23791_6_gram34_run64_eq : (box23791_6_gram34_run32.bind (run row23791Orientation.signs 32 0x764074a994a797a4975373827532648174614061762164909460321071b4b18487b284b27382b1826481428174614061762164909460b27387b284b2b38273826481428182614061)) = box23791_6_gram34_run64 := by decide +kernel

private def box23791_6_gram34_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram34_run64.bind (run row23791Orientation.signs 4 0x764074a994a797a4))).map Grid.toRows)
private def box23791_6_gram34_run96 : Option (Grid 12) := box23791_6_gram34_run96Rows.map Grid.ofRows
private theorem box23791_6_gram34_run96_eq : (box23791_6_gram34_run64.bind (run row23791Orientation.signs 4 0x764074a994a797a4)) = box23791_6_gram34_run96 := by decide +kernel

private theorem box23791_6_gram34_run : box23791_6_gram30_right.bind (run row23791Orientation.signs 100 0x764074a994a797a4975373827532648174614061762164909460321071b4b18487b284b27382b1826481428174614061762164909460b27387b284b2b38273826481428182614061b27387b284b2b382738264814281b27387b284b2b3827382813284b1b27387b2b382b18242818261b273b38261526052813282614251732153215021213071203210b184b273b38261528132548182617321213071203210b273b38261528532813282617321213071203210b287615287328132872173212130732071203210) = box23791_6_gram34_run96 :=
  run_from_eq row23791Orientation.signs 32 68 0x764074a994a797a4975373827532648174614061762164909460321071b4b18487b284b27382b1826481428174614061762164909460b27387b284b2b38273826481428182614061b27387b284b2b382738264814281b27387b284b2b3827382813284b1b27387b2b382b18242818261b273b38261526052813282614251732153215021213071203210b184b273b38261528132548182617321213071203210b273b38261528532813282617321213071203210b287615287328132872173212130732071203210 box23791_6_gram34_run0_eq (run_from_eq row23791Orientation.signs 32 36 0x764074a994a797a4975373827532648174614061762164909460321071b4b18487b284b27382b1826481428174614061762164909460b27387b284b2b38273826481428182614061b27387b284b2b382738264814281b27387b284b2b3827382813284b1b27387b2b382b18242818261b273b3826152605281328261425173215321502121307120 box23791_6_gram34_run32_eq (run_from_eq row23791Orientation.signs 32 4 0x764074a994a797a4975373827532648174614061762164909460321071b4b18487b284b27382b1826481428174614061762164909460b27387b284b2b38273826481428182614061 box23791_6_gram34_run64_eq (box23791_6_gram34_run96_eq)))

def box23791_6_gram34 : Tree 12 := .close 100 0x764074a994a797a4975373827532648174614061762164909460321071b4b18487b284b27382b1826481428174614061762164909460b27387b284b2b38273826481428182614061b27387b284b2b382738264814281b27387b284b2b3827382813284b1b27387b2b382b18242818261b273b38261526052813282614251732153215021213071203210b184b273b38261528132548182617321213071203210b273b38261528532813282617321213071203210b287615287328132872173212130732071203210
private theorem box23791_6_gram34_checked : box23791_6_gram34.checkToFrom row23791Orientation.signs (fun _ => false) box23791_6_gram30_right = true :=
  Tree.checkToFrom_close_eq box23791_6_gram34_run (by decide +kernel)

def box23791_6_gram30 : Tree 12 := .split 0 0x0 1 2 (82171175363008) box23791_6_gram31 box23791_6_gram34
private theorem box23791_6_gram30_checked : box23791_6_gram30.checkToFrom row23791Orientation.signs (fun _ => false) box23791_6_gram20_right = true :=
  Tree.checkToFrom_split_eq box23791_6_gram30_run box23791_6_gram30_left_eq box23791_6_gram30_right_eq box23791_6_gram31_checked box23791_6_gram34_checked

def box23791_6_gram20 : Tree 12 := .split 4 0x2130321021303210 0 7 (162989985426645) box23791_6_gram21 box23791_6_gram30
theorem box23791_6_gram20_checked : box23791_6_gram20.checkToFrom row23791Orientation.signs (fun _ => false) box23791_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box23791_6_gram20_run box23791_6_gram20_left_eq box23791_6_gram20_right_eq box23791_6_gram21_checked box23791_6_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
