module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box09.Bounds

/-! # Gram checks for row 23791 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23791_9_gram32_run : box23791_9_gram0_right.bind (run row23791Orientation.signs 0 0x0) = box23791_9_gram0_right :=
  run_from_zero row23791Orientation.signs 0 box23791_9_gram0_right

private def box23791_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram0_right 0 0 0 7 (164925463894607) false).map Grid.toRows)
private def box23791_9_gram32_left : Option (Grid 12) := box23791_9_gram32_leftRows.map Grid.ofRows
private theorem box23791_9_gram32_left_eq : splitChild? row23791Orientation.signs box23791_9_gram0_right 0 0 0 7 (164925463894607) false = box23791_9_gram32_left := by decide +kernel

private def box23791_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram0_right 0 0 0 7 (164925463894607) true).map Grid.toRows)
private def box23791_9_gram32_right : Option (Grid 12) := box23791_9_gram32_rightRows.map Grid.ofRows
private theorem box23791_9_gram32_right_eq : splitChild? row23791Orientation.signs box23791_9_gram0_right 0 0 0 7 (164925463894607) true = box23791_9_gram32_right := by decide +kernel

private theorem box23791_9_gram33_run : box23791_9_gram32_left.bind (run row23791Orientation.signs 0 0x0) = box23791_9_gram32_left :=
  run_from_zero row23791Orientation.signs 0 box23791_9_gram32_left

private def box23791_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram32_left 0 0 1 2 (84572268921192) false).map Grid.toRows)
private def box23791_9_gram33_left : Option (Grid 12) := box23791_9_gram33_leftRows.map Grid.ofRows
private theorem box23791_9_gram33_left_eq : splitChild? row23791Orientation.signs box23791_9_gram32_left 0 0 1 2 (84572268921192) false = box23791_9_gram33_left := by decide +kernel

private def box23791_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram32_left 0 0 1 2 (84572268921192) true).map Grid.toRows)
private def box23791_9_gram33_right : Option (Grid 12) := box23791_9_gram33_rightRows.map Grid.ofRows
private theorem box23791_9_gram33_right_eq : splitChild? row23791Orientation.signs box23791_9_gram32_left 0 0 1 2 (84572268921192) true = box23791_9_gram33_right := by decide +kernel

private def box23791_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram33_left.bind (run row23791Orientation.signs 13 0x6481b18461528132842121603210605250212160605250214210))).map Grid.toRows)
private def box23791_9_gram34_run0 : Option (Grid 12) := box23791_9_gram34_run0Rows.map Grid.ofRows
private theorem box23791_9_gram34_run0_eq : (box23791_9_gram33_left.bind (run row23791Orientation.signs 13 0x6481b18461528132842121603210605250212160605250214210)) = box23791_9_gram34_run0 := by decide +kernel

private theorem box23791_9_gram34_run : box23791_9_gram33_left.bind (run row23791Orientation.signs 13 0x6481b18461528132842121603210605250212160605250214210) = box23791_9_gram34_run0 :=
  box23791_9_gram34_run0_eq

private def box23791_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram34_run0 0 0 0 7 (143647074737990) false).map Grid.toRows)
private def box23791_9_gram34_left : Option (Grid 12) := box23791_9_gram34_leftRows.map Grid.ofRows
private theorem box23791_9_gram34_left_eq : splitChild? row23791Orientation.signs box23791_9_gram34_run0 0 0 0 7 (143647074737990) false = box23791_9_gram34_left := by decide +kernel

private def box23791_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram34_run0 0 0 0 7 (143647074737990) true).map Grid.toRows)
private def box23791_9_gram34_right : Option (Grid 12) := box23791_9_gram34_rightRows.map Grid.ofRows
private theorem box23791_9_gram34_right_eq : splitChild? row23791Orientation.signs box23791_9_gram34_run0 0 0 0 7 (143647074737990) true = box23791_9_gram34_right := by decide +kernel

private def box23791_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram34_left.bind (run row23791Orientation.signs 6 0xb28781328761826171607620))).map Grid.toRows)
private def box23791_9_gram35_run0 : Option (Grid 12) := box23791_9_gram35_run0Rows.map Grid.ofRows
private theorem box23791_9_gram35_run0_eq : (box23791_9_gram34_left.bind (run row23791Orientation.signs 6 0xb28781328761826171607620)) = box23791_9_gram35_run0 := by decide +kernel

private theorem box23791_9_gram35_run : box23791_9_gram34_left.bind (run row23791Orientation.signs 6 0xb28781328761826171607620) = box23791_9_gram35_run0 :=
  box23791_9_gram35_run0_eq

private def box23791_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram35_run0 0 0 1 2 (71324576779348) false).map Grid.toRows)
private def box23791_9_gram35_left : Option (Grid 12) := box23791_9_gram35_leftRows.map Grid.ofRows
private theorem box23791_9_gram35_left_eq : splitChild? row23791Orientation.signs box23791_9_gram35_run0 0 0 1 2 (71324576779348) false = box23791_9_gram35_left := by decide +kernel

private def box23791_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram35_run0 0 0 1 2 (71324576779348) true).map Grid.toRows)
private def box23791_9_gram35_right : Option (Grid 12) := box23791_9_gram35_rightRows.map Grid.ofRows
private theorem box23791_9_gram35_right_eq : splitChild? row23791Orientation.signs box23791_9_gram35_run0 0 0 1 2 (71324576779348) true = box23791_9_gram35_right := by decide +kernel

private def box23791_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram35_left.bind (run row23791Orientation.signs 24 0x7621761071b4b184b182813282618421746021607620b273b38260528132b27182617351325164217321502171206120))).map Grid.toRows)
private def box23791_9_gram36_run0 : Option (Grid 12) := box23791_9_gram36_run0Rows.map Grid.ofRows
private theorem box23791_9_gram36_run0_eq : (box23791_9_gram35_left.bind (run row23791Orientation.signs 24 0x7621761071b4b184b182813282618421746021607620b273b38260528132b27182617351325164217321502171206120)) = box23791_9_gram36_run0 := by decide +kernel

private theorem box23791_9_gram36_run : box23791_9_gram35_left.bind (run row23791Orientation.signs 24 0x7621761071b4b184b182813282618421746021607620b273b38260528132b27182617351325164217321502171206120) = box23791_9_gram36_run0 :=
  box23791_9_gram36_run0_eq

def box23791_9_gram36 : Tree 12 := .close 24 0x7621761071b4b184b182813282618421746021607620b273b38260528132b27182617351325164217321502171206120
private theorem box23791_9_gram36_checked : box23791_9_gram36.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram35_left = true :=
  Tree.checkToFrom_close_eq box23791_9_gram36_run (by decide +kernel)

private def box23791_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram35_right.bind (run row23791Orientation.signs 32 0x217071b4b18484b2b182745171b4b184b273b382b182813254818421b273b38282617451b273b382813254814281826174606410b28761528732853275328132826187217321732071203210))).map Grid.toRows)
private def box23791_9_gram37_run0 : Option (Grid 12) := box23791_9_gram37_run0Rows.map Grid.ofRows
private theorem box23791_9_gram37_run0_eq : (box23791_9_gram35_right.bind (run row23791Orientation.signs 32 0x217071b4b18484b2b182745171b4b184b273b382b182813254818421b273b38282617451b273b382813254814281826174606410b28761528732853275328132826187217321732071203210)) = box23791_9_gram37_run0 := by decide +kernel

private def box23791_9_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram37_run0.bind (run row23791Orientation.signs 6 0x217071b4b18484b2b1827451))).map Grid.toRows)
private def box23791_9_gram37_run32 : Option (Grid 12) := box23791_9_gram37_run32Rows.map Grid.ofRows
private theorem box23791_9_gram37_run32_eq : (box23791_9_gram37_run0.bind (run row23791Orientation.signs 6 0x217071b4b18484b2b1827451)) = box23791_9_gram37_run32 := by decide +kernel

private theorem box23791_9_gram37_run : box23791_9_gram35_right.bind (run row23791Orientation.signs 38 0x217071b4b18484b2b182745171b4b184b273b382b182813254818421b273b38282617451b273b382813254814281826174606410b28761528732853275328132826187217321732071203210) = box23791_9_gram37_run32 :=
  run_from_eq row23791Orientation.signs 32 6 0x217071b4b18484b2b182745171b4b184b273b382b182813254818421b273b38282617451b273b382813254814281826174606410b28761528732853275328132826187217321732071203210 box23791_9_gram37_run0_eq (box23791_9_gram37_run32_eq)

def box23791_9_gram37 : Tree 12 := .close 38 0x217071b4b18484b2b182745171b4b184b273b382b182813254818421b273b38282617451b273b382813254814281826174606410b28761528732853275328132826187217321732071203210
private theorem box23791_9_gram37_checked : box23791_9_gram37.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram35_right = true :=
  Tree.checkToFrom_close_eq box23791_9_gram37_run (by decide +kernel)

def box23791_9_gram35 : Tree 12 := .split 6 0xb28781328761826171607620 1 2 (71324576779348) box23791_9_gram36 box23791_9_gram37
private theorem box23791_9_gram35_checked : box23791_9_gram35.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram34_left = true :=
  Tree.checkToFrom_split_eq box23791_9_gram35_run box23791_9_gram35_left_eq box23791_9_gram35_right_eq box23791_9_gram36_checked box23791_9_gram37_checked

private def box23791_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram34_right.bind (run row23791Orientation.signs 3 0xb28781328261))).map Grid.toRows)
private def box23791_9_gram38_run0 : Option (Grid 12) := box23791_9_gram38_run0Rows.map Grid.ofRows
private theorem box23791_9_gram38_run0_eq : (box23791_9_gram34_right.bind (run row23791Orientation.signs 3 0xb28781328261)) = box23791_9_gram38_run0 := by decide +kernel

private theorem box23791_9_gram38_run : box23791_9_gram34_right.bind (run row23791Orientation.signs 3 0xb28781328261) = box23791_9_gram38_run0 :=
  box23791_9_gram38_run0_eq

private def box23791_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram38_run0 0 0 1 2 (71324576779348) false).map Grid.toRows)
private def box23791_9_gram38_left : Option (Grid 12) := box23791_9_gram38_leftRows.map Grid.ofRows
private theorem box23791_9_gram38_left_eq : splitChild? row23791Orientation.signs box23791_9_gram38_run0 0 0 1 2 (71324576779348) false = box23791_9_gram38_left := by decide +kernel

private def box23791_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram38_run0 0 0 1 2 (71324576779348) true).map Grid.toRows)
private def box23791_9_gram38_right : Option (Grid 12) := box23791_9_gram38_rightRows.map Grid.ofRows
private theorem box23791_9_gram38_right_eq : splitChild? row23791Orientation.signs box23791_9_gram38_run0 0 0 1 2 (71324576779348) true = box23791_9_gram38_right := by decide +kernel

private def box23791_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram38_left.bind (run row23791Orientation.signs 32 0xb681b64164b06490948094a7b18490839863975384b2b182b0829762956275328132b681b2718261806192317621732153218021746071602160762073206410631042b7918671b4b18492839863b1826352605284328132b2717461826132517621642153215021712061204210))).map Grid.toRows)
private def box23791_9_gram39_run0 : Option (Grid 12) := box23791_9_gram39_run0Rows.map Grid.ofRows
private theorem box23791_9_gram39_run0_eq : (box23791_9_gram38_left.bind (run row23791Orientation.signs 32 0xb681b64164b06490948094a7b18490839863975384b2b182b0829762956275328132b681b2718261806192317621732153218021746071602160762073206410631042b7918671b4b18492839863b1826352605284328132b2717461826132517621642153215021712061204210)) = box23791_9_gram39_run0 := by decide +kernel

private def box23791_9_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram39_run0.bind (run row23791Orientation.signs 23 0xb681b64164b06490948094a7b18490839863975384b2b182b0829762956275328132b681b2718261806192317621))).map Grid.toRows)
private def box23791_9_gram39_run32 : Option (Grid 12) := box23791_9_gram39_run32Rows.map Grid.ofRows
private theorem box23791_9_gram39_run32_eq : (box23791_9_gram39_run0.bind (run row23791Orientation.signs 23 0xb681b64164b06490948094a7b18490839863975384b2b182b0829762956275328132b681b2718261806192317621)) = box23791_9_gram39_run32 := by decide +kernel

private theorem box23791_9_gram39_run : box23791_9_gram38_left.bind (run row23791Orientation.signs 55 0xb681b64164b06490948094a7b18490839863975384b2b182b0829762956275328132b681b2718261806192317621732153218021746071602160762073206410631042b7918671b4b18492839863b1826352605284328132b2717461826132517621642153215021712061204210) = box23791_9_gram39_run32 :=
  run_from_eq row23791Orientation.signs 32 23 0xb681b64164b06490948094a7b18490839863975384b2b182b0829762956275328132b681b2718261806192317621732153218021746071602160762073206410631042b7918671b4b18492839863b1826352605284328132b2717461826132517621642153215021712061204210 box23791_9_gram39_run0_eq (box23791_9_gram39_run32_eq)

def box23791_9_gram39 : Tree 12 := .close 55 0xb681b64164b06490948094a7b18490839863975384b2b182b0829762956275328132b681b2718261806192317621732153218021746071602160762073206410631042b7918671b4b18492839863b1826352605284328132b2717461826132517621642153215021712061204210
private theorem box23791_9_gram39_checked : box23791_9_gram39.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram38_left = true :=
  Tree.checkToFrom_close_eq box23791_9_gram39_run (by decide +kernel)

private def box23791_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram38_right.bind (run row23791Orientation.signs 32 0x42a7a297a29697a4a674975373829562753287b1748164814281826194319231872171b4b184928387b284b243b2b382b1829162813242818261748042b791869283b27387b284b2b38281328032428187618261806176218421b2739863b382635261528132b271826173215321732071203210))).map Grid.toRows)
private def box23791_9_gram40_run0 : Option (Grid 12) := box23791_9_gram40_run0Rows.map Grid.ofRows
private theorem box23791_9_gram40_run0_eq : (box23791_9_gram38_right.bind (run row23791Orientation.signs 32 0x42a7a297a29697a4a674975373829562753287b1748164814281826194319231872171b4b184928387b284b243b2b382b1829162813242818261748042b791869283b27387b284b2b38281328032428187618261806176218421b2739863b382635261528132b271826173215321732071203210)) = box23791_9_gram40_run0 := by decide +kernel

private def box23791_9_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram40_run0.bind (run row23791Orientation.signs 26 0x42a7a297a29697a4a674975373829562753287b1748164814281826194319231872171b4b184928387b284b243b2b382b1829162))).map Grid.toRows)
private def box23791_9_gram40_run32 : Option (Grid 12) := box23791_9_gram40_run32Rows.map Grid.ofRows
private theorem box23791_9_gram40_run32_eq : (box23791_9_gram40_run0.bind (run row23791Orientation.signs 26 0x42a7a297a29697a4a674975373829562753287b1748164814281826194319231872171b4b184928387b284b243b2b382b1829162)) = box23791_9_gram40_run32 := by decide +kernel

private theorem box23791_9_gram40_run : box23791_9_gram38_right.bind (run row23791Orientation.signs 58 0x42a7a297a29697a4a674975373829562753287b1748164814281826194319231872171b4b184928387b284b243b2b382b1829162813242818261748042b791869283b27387b284b2b38281328032428187618261806176218421b2739863b382635261528132b271826173215321732071203210) = box23791_9_gram40_run32 :=
  run_from_eq row23791Orientation.signs 32 26 0x42a7a297a29697a4a674975373829562753287b1748164814281826194319231872171b4b184928387b284b243b2b382b1829162813242818261748042b791869283b27387b284b2b38281328032428187618261806176218421b2739863b382635261528132b271826173215321732071203210 box23791_9_gram40_run0_eq (box23791_9_gram40_run32_eq)

def box23791_9_gram40 : Tree 12 := .close 58 0x42a7a297a29697a4a674975373829562753287b1748164814281826194319231872171b4b184928387b284b243b2b382b1829162813242818261748042b791869283b27387b284b2b38281328032428187618261806176218421b2739863b382635261528132b271826173215321732071203210
private theorem box23791_9_gram40_checked : box23791_9_gram40.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram38_right = true :=
  Tree.checkToFrom_close_eq box23791_9_gram40_run (by decide +kernel)

def box23791_9_gram38 : Tree 12 := .split 3 0xb28781328261 1 2 (71324576779348) box23791_9_gram39 box23791_9_gram40
private theorem box23791_9_gram38_checked : box23791_9_gram38.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram34_right = true :=
  Tree.checkToFrom_split_eq box23791_9_gram38_run box23791_9_gram38_left_eq box23791_9_gram38_right_eq box23791_9_gram39_checked box23791_9_gram40_checked

def box23791_9_gram34 : Tree 12 := .split 13 0x6481b18461528132842121603210605250212160605250214210 0 7 (143647074737990) box23791_9_gram35 box23791_9_gram38
private theorem box23791_9_gram34_checked : box23791_9_gram34.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram33_left = true :=
  Tree.checkToFrom_split_eq box23791_9_gram34_run box23791_9_gram34_left_eq box23791_9_gram34_right_eq box23791_9_gram35_checked box23791_9_gram38_checked

private def box23791_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram33_right.bind (run row23791Orientation.signs 32 0x4251b382548182619231b2879186928398638732853281328032428182619160635261526052813282618721732153215021213071203210813282612130321021303210615281322130321021307320321021303210))).map Grid.toRows)
private def box23791_9_gram41_run0 : Option (Grid 12) := box23791_9_gram41_run0Rows.map Grid.ofRows
private theorem box23791_9_gram41_run0_eq : (box23791_9_gram33_right.bind (run row23791Orientation.signs 32 0x4251b382548182619231b2879186928398638732853281328032428182619160635261526052813282618721732153215021213071203210813282612130321021303210615281322130321021307320321021303210)) = box23791_9_gram41_run0 := by decide +kernel

private def box23791_9_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram41_run0.bind (run row23791Orientation.signs 11 0x4251b382548182619231b28791869283986387328532))).map Grid.toRows)
private def box23791_9_gram41_run32 : Option (Grid 12) := box23791_9_gram41_run32Rows.map Grid.ofRows
private theorem box23791_9_gram41_run32_eq : (box23791_9_gram41_run0.bind (run row23791Orientation.signs 11 0x4251b382548182619231b28791869283986387328532)) = box23791_9_gram41_run32 := by decide +kernel

private theorem box23791_9_gram41_run : box23791_9_gram33_right.bind (run row23791Orientation.signs 43 0x4251b382548182619231b2879186928398638732853281328032428182619160635261526052813282618721732153215021213071203210813282612130321021303210615281322130321021307320321021303210) = box23791_9_gram41_run32 :=
  run_from_eq row23791Orientation.signs 32 11 0x4251b382548182619231b2879186928398638732853281328032428182619160635261526052813282618721732153215021213071203210813282612130321021303210615281322130321021307320321021303210 box23791_9_gram41_run0_eq (box23791_9_gram41_run32_eq)

private def box23791_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram41_run32 0 0 0 7 (143647074737990) false).map Grid.toRows)
private def box23791_9_gram41_left : Option (Grid 12) := box23791_9_gram41_leftRows.map Grid.ofRows
private theorem box23791_9_gram41_left_eq : splitChild? row23791Orientation.signs box23791_9_gram41_run32 0 0 0 7 (143647074737990) false = box23791_9_gram41_left := by decide +kernel

private def box23791_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram41_run32 0 0 0 7 (143647074737990) true).map Grid.toRows)
private def box23791_9_gram41_right : Option (Grid 12) := box23791_9_gram41_rightRows.map Grid.ofRows
private theorem box23791_9_gram41_right_eq : splitChild? row23791Orientation.signs box23791_9_gram41_run32 0 0 0 7 (143647074737990) true = box23791_9_gram41_right := by decide +kernel

private def box23791_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram41_left.bind (run row23791Orientation.signs 32 0x74a994a7948697a4975384b275327481648142818761762173216490948094a771b4b184b27384b2b382b182748164814281748084b284b1b273b382b182b273b382b273b382b27397537532872173217120))).map Grid.toRows)
private def box23791_9_gram42_run0 : Option (Grid 12) := box23791_9_gram42_run0Rows.map Grid.ofRows
private theorem box23791_9_gram42_run0_eq : (box23791_9_gram41_left.bind (run row23791Orientation.signs 32 0x74a994a7948697a4975384b275327481648142818761762173216490948094a771b4b184b27384b2b382b182748164814281748084b284b1b273b382b182b273b382b273b382b27397537532872173217120)) = box23791_9_gram42_run0 := by decide +kernel

private def box23791_9_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram42_run0.bind (run row23791Orientation.signs 9 0x74a994a7948697a4975384b2753274816481))).map Grid.toRows)
private def box23791_9_gram42_run32 : Option (Grid 12) := box23791_9_gram42_run32Rows.map Grid.ofRows
private theorem box23791_9_gram42_run32_eq : (box23791_9_gram42_run0.bind (run row23791Orientation.signs 9 0x74a994a7948697a4975384b2753274816481)) = box23791_9_gram42_run32 := by decide +kernel

private theorem box23791_9_gram42_run : box23791_9_gram41_left.bind (run row23791Orientation.signs 41 0x74a994a7948697a4975384b275327481648142818761762173216490948094a771b4b184b27384b2b382b182748164814281748084b284b1b273b382b182b273b382b273b382b27397537532872173217120) = box23791_9_gram42_run32 :=
  run_from_eq row23791Orientation.signs 32 9 0x74a994a7948697a4975384b275327481648142818761762173216490948094a771b4b184b27384b2b382b182748164814281748084b284b1b273b382b182b273b382b273b382b27397537532872173217120 box23791_9_gram42_run0_eq (box23791_9_gram42_run32_eq)

def box23791_9_gram42 : Tree 12 := .close 41 0x74a994a7948697a4975384b275327481648142818761762173216490948094a771b4b184b27384b2b382b182748164814281748084b284b1b273b382b182b273b382b273b382b27397537532872173217120
private theorem box23791_9_gram42_checked : box23791_9_gram42.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram41_left = true :=
  Tree.checkToFrom_close_eq box23791_9_gram42_run (by decide +kernel)

private def box23791_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram41_right.bind (run row23791Orientation.signs 32 0x429894a742a7a29697a4a67484b274816481428187619431762194a771b497a4b184b27387b284b243b2b382b18274814281943171b4b184b27387b284b243b2b382b18284b1b273b382b1827451b273975387327532732173207120))).map Grid.toRows)
private def box23791_9_gram43_run0 : Option (Grid 12) := box23791_9_gram43_run0Rows.map Grid.ofRows
private theorem box23791_9_gram43_run0_eq : (box23791_9_gram41_right.bind (run row23791Orientation.signs 32 0x429894a742a7a29697a4a67484b274816481428187619431762194a771b497a4b184b27387b284b243b2b382b18274814281943171b4b184b27387b284b243b2b382b18284b1b273b382b1827451b273975387327532732173207120)) = box23791_9_gram43_run0 := by decide +kernel

private def box23791_9_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram43_run0.bind (run row23791Orientation.signs 14 0x429894a742a7a29697a4a67484b274816481428187619431762194a7))).map Grid.toRows)
private def box23791_9_gram43_run32 : Option (Grid 12) := box23791_9_gram43_run32Rows.map Grid.ofRows
private theorem box23791_9_gram43_run32_eq : (box23791_9_gram43_run0.bind (run row23791Orientation.signs 14 0x429894a742a7a29697a4a67484b274816481428187619431762194a7)) = box23791_9_gram43_run32 := by decide +kernel

private theorem box23791_9_gram43_run : box23791_9_gram41_right.bind (run row23791Orientation.signs 46 0x429894a742a7a29697a4a67484b274816481428187619431762194a771b497a4b184b27387b284b243b2b382b18274814281943171b4b184b27387b284b243b2b382b18284b1b273b382b1827451b273975387327532732173207120) = box23791_9_gram43_run32 :=
  run_from_eq row23791Orientation.signs 32 14 0x429894a742a7a29697a4a67484b274816481428187619431762194a771b497a4b184b27387b284b243b2b382b18274814281943171b4b184b27387b284b243b2b382b18284b1b273b382b1827451b273975387327532732173207120 box23791_9_gram43_run0_eq (box23791_9_gram43_run32_eq)

def box23791_9_gram43 : Tree 12 := .close 46 0x429894a742a7a29697a4a67484b274816481428187619431762194a771b497a4b184b27387b284b243b2b382b18274814281943171b4b184b27387b284b243b2b382b18284b1b273b382b1827451b273975387327532732173207120
private theorem box23791_9_gram43_checked : box23791_9_gram43.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram41_right = true :=
  Tree.checkToFrom_close_eq box23791_9_gram43_run (by decide +kernel)

def box23791_9_gram41 : Tree 12 := .split 43 0x4251b382548182619231b2879186928398638732853281328032428182619160635261526052813282618721732153215021213071203210813282612130321021303210615281322130321021307320321021303210 0 7 (143647074737990) box23791_9_gram42 box23791_9_gram43
private theorem box23791_9_gram41_checked : box23791_9_gram41.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram33_right = true :=
  Tree.checkToFrom_split_eq box23791_9_gram41_run box23791_9_gram41_left_eq box23791_9_gram41_right_eq box23791_9_gram42_checked box23791_9_gram43_checked

def box23791_9_gram33 : Tree 12 := .split 0 0x0 1 2 (84572268921192) box23791_9_gram34 box23791_9_gram41
private theorem box23791_9_gram33_checked : box23791_9_gram33.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram32_left = true :=
  Tree.checkToFrom_split_eq box23791_9_gram33_run box23791_9_gram33_left_eq box23791_9_gram33_right_eq box23791_9_gram34_checked box23791_9_gram41_checked

private theorem box23791_9_gram44_run : box23791_9_gram32_right.bind (run row23791Orientation.signs 0 0x0) = box23791_9_gram32_right :=
  run_from_zero row23791Orientation.signs 0 box23791_9_gram32_right

private def box23791_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram32_right 0 0 1 2 (84572268921192) false).map Grid.toRows)
private def box23791_9_gram44_left : Option (Grid 12) := box23791_9_gram44_leftRows.map Grid.ofRows
private theorem box23791_9_gram44_left_eq : splitChild? row23791Orientation.signs box23791_9_gram32_right 0 0 1 2 (84572268921192) false = box23791_9_gram44_left := by decide +kernel

private def box23791_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram32_right 0 0 1 2 (84572268921192) true).map Grid.toRows)
private def box23791_9_gram44_right : Option (Grid 12) := box23791_9_gram44_rightRows.map Grid.ofRows
private theorem box23791_9_gram44_right_eq : splitChild? row23791Orientation.signs box23791_9_gram32_right 0 0 1 2 (84572268921192) true = box23791_9_gram44_right := by decide +kernel

private def box23791_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram44_left.bind (run row23791Orientation.signs 22 0x6052813282613210b287b1846152813282618421502121606052813282613210502121606052502161204210))).map Grid.toRows)
private def box23791_9_gram45_run0 : Option (Grid 12) := box23791_9_gram45_run0Rows.map Grid.ofRows
private theorem box23791_9_gram45_run0_eq : (box23791_9_gram44_left.bind (run row23791Orientation.signs 22 0x6052813282613210b287b1846152813282618421502121606052813282613210502121606052502161204210)) = box23791_9_gram45_run0 := by decide +kernel

private theorem box23791_9_gram45_run : box23791_9_gram44_left.bind (run row23791Orientation.signs 22 0x6052813282613210b287b1846152813282618421502121606052813282613210502121606052502161204210) = box23791_9_gram45_run0 :=
  box23791_9_gram45_run0_eq

private def box23791_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram45_run0 0 0 0 7 (186203853051224) false).map Grid.toRows)
private def box23791_9_gram45_left : Option (Grid 12) := box23791_9_gram45_leftRows.map Grid.ofRows
private theorem box23791_9_gram45_left_eq : splitChild? row23791Orientation.signs box23791_9_gram45_run0 0 0 0 7 (186203853051224) false = box23791_9_gram45_left := by decide +kernel

private def box23791_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram45_run0 0 0 0 7 (186203853051224) true).map Grid.toRows)
private def box23791_9_gram45_right : Option (Grid 12) := box23791_9_gram45_rightRows.map Grid.ofRows
private theorem box23791_9_gram45_right_eq : splitChild? row23791Orientation.signs box23791_9_gram45_run0 0 0 0 7 (186203853051224) true = box23791_9_gram45_right := by decide +kernel

private def box23791_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram45_left.bind (run row23791Orientation.signs 26 0x42b7b182b271b182b271b182b2717160b182b27176217160b182b27176217160b182b27176217160762171608132826176217120))).map Grid.toRows)
private def box23791_9_gram46_run0 : Option (Grid 12) := box23791_9_gram46_run0Rows.map Grid.ofRows
private theorem box23791_9_gram46_run0_eq : (box23791_9_gram45_left.bind (run row23791Orientation.signs 26 0x42b7b182b271b182b271b182b2717160b182b27176217160b182b27176217160b182b27176217160762171608132826176217120)) = box23791_9_gram46_run0 := by decide +kernel

private theorem box23791_9_gram46_run : box23791_9_gram45_left.bind (run row23791Orientation.signs 26 0x42b7b182b271b182b271b182b2717160b182b27176217160b182b27176217160b182b27176217160762171608132826176217120) = box23791_9_gram46_run0 :=
  box23791_9_gram46_run0_eq

private def box23791_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram46_run0 0 0 1 2 (71324576779348) false).map Grid.toRows)
private def box23791_9_gram46_left : Option (Grid 12) := box23791_9_gram46_leftRows.map Grid.ofRows
private theorem box23791_9_gram46_left_eq : splitChild? row23791Orientation.signs box23791_9_gram46_run0 0 0 1 2 (71324576779348) false = box23791_9_gram46_left := by decide +kernel

private def box23791_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram46_run0 0 0 1 2 (71324576779348) true).map Grid.toRows)
private def box23791_9_gram46_right : Option (Grid 12) := box23791_9_gram46_rightRows.map Grid.ofRows
private theorem box23791_9_gram46_right_eq : splitChild? row23791Orientation.signs box23791_9_gram46_run0 0 0 1 2 (71324576779348) true = box23791_9_gram46_right := by decide +kernel

private def box23791_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram46_left.bind (run row23791Orientation.signs 22 0xb372b281b2718261732171602160b18484b2b382b182605284328132b2718261325150217160712061204210))).map Grid.toRows)
private def box23791_9_gram47_run0 : Option (Grid 12) := box23791_9_gram47_run0Rows.map Grid.ofRows
private theorem box23791_9_gram47_run0_eq : (box23791_9_gram46_left.bind (run row23791Orientation.signs 22 0xb372b281b2718261732171602160b18484b2b382b182605284328132b2718261325150217160712061204210)) = box23791_9_gram47_run0 := by decide +kernel

private theorem box23791_9_gram47_run : box23791_9_gram46_left.bind (run row23791Orientation.signs 22 0xb372b281b2718261732171602160b18484b2b382b182605284328132b2718261325150217160712061204210) = box23791_9_gram47_run0 :=
  box23791_9_gram47_run0_eq

def box23791_9_gram47 : Tree 12 := .close 22 0xb372b281b2718261732171602160b18484b2b382b182605284328132b2718261325150217160712061204210
private theorem box23791_9_gram47_checked : box23791_9_gram47.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram46_left = true :=
  Tree.checkToFrom_close_eq box23791_9_gram47_run (by decide +kernel)

private def box23791_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram46_right.bind (run row23791Orientation.signs 32 0x64906470946074a994a797a49753738295627532768174816481876182614061943192319031732171609186928387b284b243b2b38273829162813264b1b68164814281826192317621716042b7b1849283b27387b284b2b382b182916281328261923176217321716091869283b2739863b3826352615260528132b27182617621842173215321502171203210))).map Grid.toRows)
private def box23791_9_gram48_run0 : Option (Grid 12) := box23791_9_gram48_run0Rows.map Grid.ofRows
private theorem box23791_9_gram48_run0_eq : (box23791_9_gram46_right.bind (run row23791Orientation.signs 32 0x64906470946074a994a797a49753738295627532768174816481876182614061943192319031732171609186928387b284b243b2b38273829162813264b1b68164814281826192317621716042b7b1849283b27387b284b2b382b182916281328261923176217321716091869283b2739863b3826352615260528132b27182617621842173215321502171203210)) = box23791_9_gram48_run0 := by decide +kernel

private def box23791_9_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram48_run0.bind (run row23791Orientation.signs 32 0x64906470946074a994a797a49753738295627532768174816481876182614061943192319031732171609186928387b284b243b2b38273829162813264b1b68164814281826192317621716042b7))).map Grid.toRows)
private def box23791_9_gram48_run32 : Option (Grid 12) := box23791_9_gram48_run32Rows.map Grid.ofRows
private theorem box23791_9_gram48_run32_eq : (box23791_9_gram48_run0.bind (run row23791Orientation.signs 32 0x64906470946074a994a797a49753738295627532768174816481876182614061943192319031732171609186928387b284b243b2b38273829162813264b1b68164814281826192317621716042b7)) = box23791_9_gram48_run32 := by decide +kernel

private def box23791_9_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram48_run32.bind (run row23791Orientation.signs 7 0x64906470946074a994a797a49753))).map Grid.toRows)
private def box23791_9_gram48_run64 : Option (Grid 12) := box23791_9_gram48_run64Rows.map Grid.ofRows
private theorem box23791_9_gram48_run64_eq : (box23791_9_gram48_run32.bind (run row23791Orientation.signs 7 0x64906470946074a994a797a49753)) = box23791_9_gram48_run64 := by decide +kernel

private theorem box23791_9_gram48_run : box23791_9_gram46_right.bind (run row23791Orientation.signs 71 0x64906470946074a994a797a49753738295627532768174816481876182614061943192319031732171609186928387b284b243b2b38273829162813264b1b68164814281826192317621716042b7b1849283b27387b284b2b382b182916281328261923176217321716091869283b2739863b3826352615260528132b27182617621842173215321502171203210) = box23791_9_gram48_run64 :=
  run_from_eq row23791Orientation.signs 32 39 0x64906470946074a994a797a49753738295627532768174816481876182614061943192319031732171609186928387b284b243b2b38273829162813264b1b68164814281826192317621716042b7b1849283b27387b284b2b382b182916281328261923176217321716091869283b2739863b3826352615260528132b27182617621842173215321502171203210 box23791_9_gram48_run0_eq (run_from_eq row23791Orientation.signs 32 7 0x64906470946074a994a797a49753738295627532768174816481876182614061943192319031732171609186928387b284b243b2b38273829162813264b1b68164814281826192317621716042b7 box23791_9_gram48_run32_eq (box23791_9_gram48_run64_eq))

def box23791_9_gram48 : Tree 12 := .close 71 0x64906470946074a994a797a49753738295627532768174816481876182614061943192319031732171609186928387b284b243b2b38273829162813264b1b68164814281826192317621716042b7b1849283b27387b284b2b382b182916281328261923176217321716091869283b2739863b3826352615260528132b27182617621842173215321502171203210
private theorem box23791_9_gram48_checked : box23791_9_gram48.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram46_right = true :=
  Tree.checkToFrom_close_eq box23791_9_gram48_run (by decide +kernel)

def box23791_9_gram46 : Tree 12 := .split 26 0x42b7b182b271b182b271b182b2717160b182b27176217160b182b27176217160b182b27176217160762171608132826176217120 1 2 (71324576779348) box23791_9_gram47 box23791_9_gram48
private theorem box23791_9_gram46_checked : box23791_9_gram46.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram45_left = true :=
  Tree.checkToFrom_split_eq box23791_9_gram46_run box23791_9_gram46_left_eq box23791_9_gram46_right_eq box23791_9_gram47_checked box23791_9_gram48_checked

private def box23791_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram45_right.bind (run row23791Orientation.signs 32 0xb061b187b18487b284328132b681b27187617621716082b7b1876175b18487b284328132b27187617621716082b76175b184876176217160617584328132826176217160617576217120))).map Grid.toRows)
private def box23791_9_gram49_run0 : Option (Grid 12) := box23791_9_gram49_run0Rows.map Grid.ofRows
private theorem box23791_9_gram49_run0_eq : (box23791_9_gram45_right.bind (run row23791Orientation.signs 32 0xb061b187b18487b284328132b681b27187617621716082b7b1876175b18487b284328132b27187617621716082b76175b184876176217160617584328132826176217160617576217120)) = box23791_9_gram49_run0 := by decide +kernel

private def box23791_9_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram49_run0.bind (run row23791Orientation.signs 5 0xb061b187b18487b28432))).map Grid.toRows)
private def box23791_9_gram49_run32 : Option (Grid 12) := box23791_9_gram49_run32Rows.map Grid.ofRows
private theorem box23791_9_gram49_run32_eq : (box23791_9_gram49_run0.bind (run row23791Orientation.signs 5 0xb061b187b18487b28432)) = box23791_9_gram49_run32 := by decide +kernel

private theorem box23791_9_gram49_run : box23791_9_gram45_right.bind (run row23791Orientation.signs 37 0xb061b187b18487b284328132b681b27187617621716082b7b1876175b18487b284328132b27187617621716082b76175b184876176217160617584328132826176217160617576217120) = box23791_9_gram49_run32 :=
  run_from_eq row23791Orientation.signs 32 5 0xb061b187b18487b284328132b681b27187617621716082b7b1876175b18487b284328132b27187617621716082b76175b184876176217160617584328132826176217160617576217120 box23791_9_gram49_run0_eq (box23791_9_gram49_run32_eq)

private def box23791_9_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram49_run32 0 0 1 2 (71324576779348) false).map Grid.toRows)
private def box23791_9_gram49_left : Option (Grid 12) := box23791_9_gram49_leftRows.map Grid.ofRows
private theorem box23791_9_gram49_left_eq : splitChild? row23791Orientation.signs box23791_9_gram49_run32 0 0 1 2 (71324576779348) false = box23791_9_gram49_left := by decide +kernel

private def box23791_9_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram49_run32 0 0 1 2 (71324576779348) true).map Grid.toRows)
private def box23791_9_gram49_right : Option (Grid 12) := box23791_9_gram49_rightRows.map Grid.ofRows
private theorem box23791_9_gram49_right_eq : splitChild? row23791Orientation.signs box23791_9_gram49_run32 0 0 1 2 (71324576779348) true = box23791_9_gram49_right := by decide +kernel

private def box23791_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram49_left.bind (run row23791Orientation.signs 21 0x20b7b076b683b283b273b382b372b07273526352b671b271826132517621732153216021216071206120))).map Grid.toRows)
private def box23791_9_gram50_run0 : Option (Grid 12) := box23791_9_gram50_run0Rows.map Grid.ofRows
private theorem box23791_9_gram50_run0_eq : (box23791_9_gram49_left.bind (run row23791Orientation.signs 21 0x20b7b076b683b283b273b382b372b07273526352b671b271826132517621732153216021216071206120)) = box23791_9_gram50_run0 := by decide +kernel

private theorem box23791_9_gram50_run : box23791_9_gram49_left.bind (run row23791Orientation.signs 21 0x20b7b076b683b283b273b382b372b07273526352b671b271826132517621732153216021216071206120) = box23791_9_gram50_run0 :=
  box23791_9_gram50_run0_eq

def box23791_9_gram50 : Tree 12 := .close 21 0x20b7b076b683b283b273b382b372b07273526352b671b271826132517621732153216021216071206120
private theorem box23791_9_gram50_checked : box23791_9_gram50.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram49_left = true :=
  Tree.checkToFrom_close_eq box23791_9_gram50_run (by decide +kernel)

private def box23791_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram49_right.bind (run row23791Orientation.signs 23 0xb287b28387b2b372872182b7b28787b2813287618261762173217160b273b382b372615260528132732150213210))).map Grid.toRows)
private def box23791_9_gram51_run0 : Option (Grid 12) := box23791_9_gram51_run0Rows.map Grid.ofRows
private theorem box23791_9_gram51_run0_eq : (box23791_9_gram49_right.bind (run row23791Orientation.signs 23 0xb287b28387b2b372872182b7b28787b2813287618261762173217160b273b382b372615260528132732150213210)) = box23791_9_gram51_run0 := by decide +kernel

private theorem box23791_9_gram51_run : box23791_9_gram49_right.bind (run row23791Orientation.signs 23 0xb287b28387b2b372872182b7b28787b2813287618261762173217160b273b382b372615260528132732150213210) = box23791_9_gram51_run0 :=
  box23791_9_gram51_run0_eq

def box23791_9_gram51 : Tree 12 := .close 23 0xb287b28387b2b372872182b7b28787b2813287618261762173217160b273b382b372615260528132732150213210
private theorem box23791_9_gram51_checked : box23791_9_gram51.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram49_right = true :=
  Tree.checkToFrom_close_eq box23791_9_gram51_run (by decide +kernel)

def box23791_9_gram49 : Tree 12 := .split 37 0xb061b187b18487b284328132b681b27187617621716082b7b1876175b18487b284328132b27187617621716082b76175b184876176217160617584328132826176217160617576217120 1 2 (71324576779348) box23791_9_gram50 box23791_9_gram51
private theorem box23791_9_gram49_checked : box23791_9_gram49.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram45_right = true :=
  Tree.checkToFrom_split_eq box23791_9_gram49_run box23791_9_gram49_left_eq box23791_9_gram49_right_eq box23791_9_gram50_checked box23791_9_gram51_checked

def box23791_9_gram45 : Tree 12 := .split 22 0x6052813282613210b287b1846152813282618421502121606052813282613210502121606052502161204210 0 7 (186203853051224) box23791_9_gram46 box23791_9_gram49
private theorem box23791_9_gram45_checked : box23791_9_gram45.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram44_left = true :=
  Tree.checkToFrom_split_eq box23791_9_gram45_run box23791_9_gram45_left_eq box23791_9_gram45_right_eq box23791_9_gram46_checked box23791_9_gram49_checked

private def box23791_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram44_right.bind (run row23791Orientation.signs 32 0xb273b3824251b273b382548182618061b273b3828132803282617321916071203210b273b3826152605285328132428182615321502121303210b273b3828132826173212130712032106152813282612130321021303210b2876152873281328761826173212130712032106152213073203210))).map Grid.toRows)
private def box23791_9_gram52_run0 : Option (Grid 12) := box23791_9_gram52_run0Rows.map Grid.ofRows
private theorem box23791_9_gram52_run0_eq : (box23791_9_gram44_right.bind (run row23791Orientation.signs 32 0xb273b3824251b273b382548182618061b273b3828132803282617321916071203210b273b3826152605285328132428182615321502121303210b273b3828132826173212130712032106152813282612130321021303210b2876152873281328761826173212130712032106152213073203210)) = box23791_9_gram52_run0 := by decide +kernel

private def box23791_9_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram52_run0.bind (run row23791Orientation.signs 26 0xb273b3824251b273b382548182618061b273b3828132803282617321916071203210b273b3826152605285328132428182615321))).map Grid.toRows)
private def box23791_9_gram52_run32 : Option (Grid 12) := box23791_9_gram52_run32Rows.map Grid.ofRows
private theorem box23791_9_gram52_run32_eq : (box23791_9_gram52_run0.bind (run row23791Orientation.signs 26 0xb273b3824251b273b382548182618061b273b3828132803282617321916071203210b273b3826152605285328132428182615321)) = box23791_9_gram52_run32 := by decide +kernel

private theorem box23791_9_gram52_run : box23791_9_gram44_right.bind (run row23791Orientation.signs 58 0xb273b3824251b273b382548182618061b273b3828132803282617321916071203210b273b3826152605285328132428182615321502121303210b273b3828132826173212130712032106152813282612130321021303210b2876152873281328761826173212130712032106152213073203210) = box23791_9_gram52_run32 :=
  run_from_eq row23791Orientation.signs 32 26 0xb273b3824251b273b382548182618061b273b3828132803282617321916071203210b273b3826152605285328132428182615321502121303210b273b3828132826173212130712032106152813282612130321021303210b2876152873281328761826173212130712032106152213073203210 box23791_9_gram52_run0_eq (box23791_9_gram52_run32_eq)

private def box23791_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram52_run32 0 0 0 7 (186203853051224) false).map Grid.toRows)
private def box23791_9_gram52_left : Option (Grid 12) := box23791_9_gram52_leftRows.map Grid.ofRows
private theorem box23791_9_gram52_left_eq : splitChild? row23791Orientation.signs box23791_9_gram52_run32 0 0 0 7 (186203853051224) false = box23791_9_gram52_left := by decide +kernel

private def box23791_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram52_run32 0 0 0 7 (186203853051224) true).map Grid.toRows)
private def box23791_9_gram52_right : Option (Grid 12) := box23791_9_gram52_rightRows.map Grid.ofRows
private theorem box23791_9_gram52_right_eq : splitChild? row23791Orientation.signs box23791_9_gram52_run32 0 0 0 7 (186203853051224) true = box23791_9_gram52_right := by decide +kernel

private def box23791_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram52_left.bind (run row23791Orientation.signs 32 0x76416490746074a994a797a497537382753276816481746140616490946094a797a4975387b284b27382768174816481428140819431b27387b284b243b2b3824281b27384b2b38284b1b273b382b18287327532762173217120))).map Grid.toRows)
private def box23791_9_gram53_run0 : Option (Grid 12) := box23791_9_gram53_run0Rows.map Grid.ofRows
private theorem box23791_9_gram53_run0_eq : (box23791_9_gram52_left.bind (run row23791Orientation.signs 32 0x76416490746074a994a797a497537382753276816481746140616490946094a797a4975387b284b27382768174816481428140819431b27387b284b243b2b3824281b27384b2b38284b1b273b382b18287327532762173217120)) = box23791_9_gram53_run0 := by decide +kernel

private def box23791_9_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram53_run0.bind (run row23791Orientation.signs 13 0x76416490746074a994a797a49753738275327681648174614061))).map Grid.toRows)
private def box23791_9_gram53_run32 : Option (Grid 12) := box23791_9_gram53_run32Rows.map Grid.ofRows
private theorem box23791_9_gram53_run32_eq : (box23791_9_gram53_run0.bind (run row23791Orientation.signs 13 0x76416490746074a994a797a49753738275327681648174614061)) = box23791_9_gram53_run32 := by decide +kernel

private theorem box23791_9_gram53_run : box23791_9_gram52_left.bind (run row23791Orientation.signs 45 0x76416490746074a994a797a497537382753276816481746140616490946094a797a4975387b284b27382768174816481428140819431b27387b284b243b2b3824281b27384b2b38284b1b273b382b18287327532762173217120) = box23791_9_gram53_run32 :=
  run_from_eq row23791Orientation.signs 32 13 0x76416490746074a994a797a497537382753276816481746140616490946094a797a4975387b284b27382768174816481428140819431b27387b284b243b2b3824281b27384b2b38284b1b273b382b18287327532762173217120 box23791_9_gram53_run0_eq (box23791_9_gram53_run32_eq)

def box23791_9_gram53 : Tree 12 := .close 45 0x76416490746074a994a797a497537382753276816481746140616490946094a797a4975387b284b27382768174816481428140819431b27387b284b243b2b3824281b27384b2b38284b1b273b382b18287327532762173217120
private theorem box23791_9_gram53_checked : box23791_9_gram53.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram52_left = true :=
  Tree.checkToFrom_close_eq box23791_9_gram53_run (by decide +kernel)

private def box23791_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram52_right.bind (run row23791Orientation.signs 16 0x32b7b283b382b372b273b3827382b37287b2b273b382738287b2b273b3727320))).map Grid.toRows)
private def box23791_9_gram54_run0 : Option (Grid 12) := box23791_9_gram54_run0Rows.map Grid.ofRows
private theorem box23791_9_gram54_run0_eq : (box23791_9_gram52_right.bind (run row23791Orientation.signs 16 0x32b7b283b382b372b273b3827382b37287b2b273b382738287b2b273b3727320)) = box23791_9_gram54_run0 := by decide +kernel

private theorem box23791_9_gram54_run : box23791_9_gram52_right.bind (run row23791Orientation.signs 16 0x32b7b283b382b372b273b3827382b37287b2b273b382738287b2b273b3727320) = box23791_9_gram54_run0 :=
  box23791_9_gram54_run0_eq

def box23791_9_gram54 : Tree 12 := .close 16 0x32b7b283b382b372b273b3827382b37287b2b273b382738287b2b273b3727320
private theorem box23791_9_gram54_checked : box23791_9_gram54.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram52_right = true :=
  Tree.checkToFrom_close_eq box23791_9_gram54_run (by decide +kernel)

def box23791_9_gram52 : Tree 12 := .split 58 0xb273b3824251b273b382548182618061b273b3828132803282617321916071203210b273b3826152605285328132428182615321502121303210b273b3828132826173212130712032106152813282612130321021303210b2876152873281328761826173212130712032106152213073203210 0 7 (186203853051224) box23791_9_gram53 box23791_9_gram54
private theorem box23791_9_gram52_checked : box23791_9_gram52.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram44_right = true :=
  Tree.checkToFrom_split_eq box23791_9_gram52_run box23791_9_gram52_left_eq box23791_9_gram52_right_eq box23791_9_gram53_checked box23791_9_gram54_checked

def box23791_9_gram44 : Tree 12 := .split 0 0x0 1 2 (84572268921192) box23791_9_gram45 box23791_9_gram52
private theorem box23791_9_gram44_checked : box23791_9_gram44.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram32_right = true :=
  Tree.checkToFrom_split_eq box23791_9_gram44_run box23791_9_gram44_left_eq box23791_9_gram44_right_eq box23791_9_gram45_checked box23791_9_gram52_checked

def box23791_9_gram32 : Tree 12 := .split 0 0x0 0 7 (164925463894607) box23791_9_gram33 box23791_9_gram44
theorem box23791_9_gram32_checked : box23791_9_gram32.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box23791_9_gram32_run box23791_9_gram32_left_eq box23791_9_gram32_right_eq box23791_9_gram33_checked box23791_9_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
