module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box13.Bounds

/-! # Gram checks for row 23791 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23791_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram54_left.bind (run row23791Orientation.signs 10 0xb287216032106152605250212160605250214210))).map Grid.toRows)
private def box23791_13_gram55_run0 : Option (Grid 12) := box23791_13_gram55_run0Rows.map Grid.ofRows
private theorem box23791_13_gram55_run0_eq : (box23791_13_gram54_left.bind (run row23791Orientation.signs 10 0xb287216032106152605250212160605250214210)) = box23791_13_gram55_run0 := by decide +kernel

private theorem box23791_13_gram55_run : box23791_13_gram54_left.bind (run row23791Orientation.signs 10 0xb287216032106152605250212160605250214210) = box23791_13_gram55_run0 :=
  box23791_13_gram55_run0_eq

private def box23791_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram55_run0 0 0 0 7 (188225993883063) false).map Grid.toRows)
private def box23791_13_gram55_left : Option (Grid 12) := box23791_13_gram55_leftRows.map Grid.ofRows
private theorem box23791_13_gram55_left_eq : splitChild? row23791Orientation.signs box23791_13_gram55_run0 0 0 0 7 (188225993883063) false = box23791_13_gram55_left := by decide +kernel

private def box23791_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram55_run0 0 0 0 7 (188225993883063) true).map Grid.toRows)
private def box23791_13_gram55_right : Option (Grid 12) := box23791_13_gram55_rightRows.map Grid.ofRows
private theorem box23791_13_gram55_right_eq : splitChild? row23791Orientation.signs box23791_13_gram55_run0 0 0 0 7 (188225993883063) true = box23791_13_gram55_right := by decide +kernel

private def box23791_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram55_left.bind (run row23791Orientation.signs 11 0x813282617621813282617160b1848132762184217120))).map Grid.toRows)
private def box23791_13_gram56_run0 : Option (Grid 12) := box23791_13_gram56_run0Rows.map Grid.ofRows
private theorem box23791_13_gram56_run0_eq : (box23791_13_gram55_left.bind (run row23791Orientation.signs 11 0x813282617621813282617160b1848132762184217120)) = box23791_13_gram56_run0 := by decide +kernel

private theorem box23791_13_gram56_run : box23791_13_gram55_left.bind (run row23791Orientation.signs 11 0x813282617621813282617160b1848132762184217120) = box23791_13_gram56_run0 :=
  box23791_13_gram56_run0_eq

private def box23791_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram56_run0 0 0 1 2 (74949481568753) false).map Grid.toRows)
private def box23791_13_gram56_left : Option (Grid 12) := box23791_13_gram56_leftRows.map Grid.ofRows
private theorem box23791_13_gram56_left_eq : splitChild? row23791Orientation.signs box23791_13_gram56_run0 0 0 1 2 (74949481568753) false = box23791_13_gram56_left := by decide +kernel

private def box23791_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram56_run0 0 0 1 2 (74949481568753) true).map Grid.toRows)
private def box23791_13_gram56_right : Option (Grid 12) := box23791_13_gram56_rightRows.map Grid.ofRows
private theorem box23791_13_gram56_right_eq : splitChild? row23791Orientation.signs box23791_13_gram56_run0 0 0 1 2 (74949481568753) true = box23791_13_gram56_right := by decide +kernel

private def box23791_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram56_left.bind (run row23791Orientation.signs 32 0x61a7a697a1b49783986387b2ba927382b18271827681a281a84192317621732184b0b9809760716021606310b287b08782969186819392839083986387b2a872a172b07291626052b27187618261806192317621802150217160216063109186a276b1848193928398639163b182b082a672635280526052853284328132b271826132517621532150219160716021607320712061204210))).map Grid.toRows)
private def box23791_13_gram57_run0 : Option (Grid 12) := box23791_13_gram57_run0Rows.map Grid.ofRows
private theorem box23791_13_gram57_run0_eq : (box23791_13_gram56_left.bind (run row23791Orientation.signs 32 0x61a7a697a1b49783986387b2ba927382b18271827681a281a84192317621732184b0b9809760716021606310b287b08782969186819392839083986387b2a872a172b07291626052b27187618261806192317621802150217160216063109186a276b1848193928398639163b182b082a672635280526052853284328132b271826132517621532150219160716021607320712061204210)) = box23791_13_gram57_run0 := by decide +kernel

private def box23791_13_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram57_run0.bind (run row23791Orientation.signs 32 0x61a7a697a1b49783986387b2ba927382b18271827681a281a84192317621732184b0b9809760716021606310b287b08782969186819392839083986387b2a872a172b07291626052b2718761826180619231762180215021))).map Grid.toRows)
private def box23791_13_gram57_run32 : Option (Grid 12) := box23791_13_gram57_run32Rows.map Grid.ofRows
private theorem box23791_13_gram57_run32_eq : (box23791_13_gram57_run0.bind (run row23791Orientation.signs 32 0x61a7a697a1b49783986387b2ba927382b18271827681a281a84192317621732184b0b9809760716021606310b287b08782969186819392839083986387b2a872a172b07291626052b2718761826180619231762180215021)) = box23791_13_gram57_run32 := by decide +kernel

private def box23791_13_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram57_run32.bind (run row23791Orientation.signs 12 0x61a7a697a1b49783986387b2ba927382b18271827681a281))).map Grid.toRows)
private def box23791_13_gram57_run64 : Option (Grid 12) := box23791_13_gram57_run64Rows.map Grid.ofRows
private theorem box23791_13_gram57_run64_eq : (box23791_13_gram57_run32.bind (run row23791Orientation.signs 12 0x61a7a697a1b49783986387b2ba927382b18271827681a281)) = box23791_13_gram57_run64 := by decide +kernel

private theorem box23791_13_gram57_run : box23791_13_gram56_left.bind (run row23791Orientation.signs 76 0x61a7a697a1b49783986387b2ba927382b18271827681a281a84192317621732184b0b9809760716021606310b287b08782969186819392839083986387b2a872a172b07291626052b27187618261806192317621802150217160216063109186a276b1848193928398639163b182b082a672635280526052853284328132b271826132517621532150219160716021607320712061204210) = box23791_13_gram57_run64 :=
  run_from_eq row23791Orientation.signs 32 44 0x61a7a697a1b49783986387b2ba927382b18271827681a281a84192317621732184b0b9809760716021606310b287b08782969186819392839083986387b2a872a172b07291626052b27187618261806192317621802150217160216063109186a276b1848193928398639163b182b082a672635280526052853284328132b271826132517621532150219160716021607320712061204210 box23791_13_gram57_run0_eq (run_from_eq row23791Orientation.signs 32 12 0x61a7a697a1b49783986387b2ba927382b18271827681a281a84192317621732184b0b9809760716021606310b287b08782969186819392839083986387b2a872a172b07291626052b2718761826180619231762180215021 box23791_13_gram57_run32_eq (box23791_13_gram57_run64_eq))

def box23791_13_gram57 : Tree 12 := .close 76 0x61a7a697a1b49783986387b2ba927382b18271827681a281a84192317621732184b0b9809760716021606310b287b08782969186819392839083986387b2a872a172b07291626052b27187618261806192317621802150217160216063109186a276b1848193928398639163b182b082a672635280526052853284328132b271826132517621532150219160716021607320712061204210
private theorem box23791_13_gram57_checked : box23791_13_gram57.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram56_left = true :=
  Tree.checkToFrom_close_eq box23791_13_gram57_run (by decide +kernel)

private def box23791_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram56_right.bind (run row23791Orientation.signs 32 0xb18484b2b182648142814061b27384b2b38264814281b27384b2b382428182619083b27384b2b38281324281826180619186b27384b2b3828132803242818261b27384b2b382813242818261b2739863b3828132b271826176216321b18463526152605281328261842173215021732071203210))).map Grid.toRows)
private def box23791_13_gram58_run0 : Option (Grid 12) := box23791_13_gram58_run0Rows.map Grid.ofRows
private theorem box23791_13_gram58_run0_eq : (box23791_13_gram56_right.bind (run row23791Orientation.signs 32 0xb18484b2b182648142814061b27384b2b38264814281b27384b2b382428182619083b27384b2b38281324281826180619186b27384b2b3828132803242818261b27384b2b382813242818261b2739863b3828132b271826176216321b18463526152605281328261842173215021732071203210)) = box23791_13_gram58_run0 := by decide +kernel

private def box23791_13_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram58_run0.bind (run row23791Orientation.signs 26 0xb18484b2b182648142814061b27384b2b38264814281b27384b2b382428182619083b27384b2b38281324281826180619186b273))).map Grid.toRows)
private def box23791_13_gram58_run32 : Option (Grid 12) := box23791_13_gram58_run32Rows.map Grid.ofRows
private theorem box23791_13_gram58_run32_eq : (box23791_13_gram58_run0.bind (run row23791Orientation.signs 26 0xb18484b2b182648142814061b27384b2b38264814281b27384b2b382428182619083b27384b2b38281324281826180619186b273)) = box23791_13_gram58_run32 := by decide +kernel

private theorem box23791_13_gram58_run : box23791_13_gram56_right.bind (run row23791Orientation.signs 58 0xb18484b2b182648142814061b27384b2b38264814281b27384b2b382428182619083b27384b2b38281324281826180619186b27384b2b3828132803242818261b27384b2b382813242818261b2739863b3828132b271826176216321b18463526152605281328261842173215021732071203210) = box23791_13_gram58_run32 :=
  run_from_eq row23791Orientation.signs 32 26 0xb18484b2b182648142814061b27384b2b38264814281b27384b2b382428182619083b27384b2b38281324281826180619186b27384b2b3828132803242818261b27384b2b382813242818261b2739863b3828132b271826176216321b18463526152605281328261842173215021732071203210 box23791_13_gram58_run0_eq (box23791_13_gram58_run32_eq)

private def box23791_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram58_run32 0 0 0 7 (177858997906808) false).map Grid.toRows)
private def box23791_13_gram58_left : Option (Grid 12) := box23791_13_gram58_leftRows.map Grid.ofRows
private theorem box23791_13_gram58_left_eq : splitChild? row23791Orientation.signs box23791_13_gram58_run32 0 0 0 7 (177858997906808) false = box23791_13_gram58_left := by decide +kernel

private def box23791_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram58_run32 0 0 0 7 (177858997906808) true).map Grid.toRows)
private def box23791_13_gram58_right : Option (Grid 12) := box23791_13_gram58_rightRows.map Grid.ofRows
private theorem box23791_13_gram58_right_eq : splitChild? row23791Orientation.signs box23791_13_gram58_run32 0 0 0 7 (177858997906808) true = box23791_13_gram58_right := by decide +kernel

private def box23791_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram58_left.bind (run row23791Orientation.signs 32 0x90a7a097a09697a490a4a6939783908387b2a382a372a072a842a281428174614061a84194a0649094609840a64074a994a7a89697a4a194a094a6749783b27387b284b2b382a172a0726481428174614061732164909460716094a742a797a49783b273a24387b284b243b2b3824382a37264814281406176217321946074607160a2b794a797a4ba749783b27387b284b2b38264814281b2718761406176217321946074607120))).map Grid.toRows)
private def box23791_13_gram59_run0 : Option (Grid 12) := box23791_13_gram59_run0Rows.map Grid.ofRows
private theorem box23791_13_gram59_run0_eq : (box23791_13_gram58_left.bind (run row23791Orientation.signs 32 0x90a7a097a09697a490a4a6939783908387b2a382a372a072a842a281428174614061a84194a0649094609840a64074a994a7a89697a4a194a094a6749783b27387b284b2b382a172a0726481428174614061732164909460716094a742a797a49783b273a24387b284b243b2b3824382a37264814281406176217321946074607160a2b794a797a4ba749783b27387b284b2b38264814281b2718761406176217321946074607120)) = box23791_13_gram59_run0 := by decide +kernel

private def box23791_13_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram59_run0.bind (run row23791Orientation.signs 32 0x90a7a097a09697a490a4a6939783908387b2a382a372a072a842a281428174614061a84194a0649094609840a64074a994a7a89697a4a194a094a6749783b27387b284b2b382a172a0726481428174614061732164909460716094a742a797a49783b273a24387b2))).map Grid.toRows)
private def box23791_13_gram59_run32 : Option (Grid 12) := box23791_13_gram59_run32Rows.map Grid.ofRows
private theorem box23791_13_gram59_run32_eq : (box23791_13_gram59_run0.bind (run row23791Orientation.signs 32 0x90a7a097a09697a490a4a6939783908387b2a382a372a072a842a281428174614061a84194a0649094609840a64074a994a7a89697a4a194a094a6749783b27387b284b2b382a172a0726481428174614061732164909460716094a742a797a49783b273a24387b2)) = box23791_13_gram59_run32 := by decide +kernel

private def box23791_13_gram59_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram59_run32.bind (run row23791Orientation.signs 20 0x90a7a097a09697a490a4a6939783908387b2a382a372a072a842a281428174614061a84194a06490))).map Grid.toRows)
private def box23791_13_gram59_run64 : Option (Grid 12) := box23791_13_gram59_run64Rows.map Grid.ofRows
private theorem box23791_13_gram59_run64_eq : (box23791_13_gram59_run32.bind (run row23791Orientation.signs 20 0x90a7a097a09697a490a4a6939783908387b2a382a372a072a842a281428174614061a84194a06490)) = box23791_13_gram59_run64 := by decide +kernel

private theorem box23791_13_gram59_run : box23791_13_gram58_left.bind (run row23791Orientation.signs 84 0x90a7a097a09697a490a4a6939783908387b2a382a372a072a842a281428174614061a84194a0649094609840a64074a994a7a89697a4a194a094a6749783b27387b284b2b382a172a0726481428174614061732164909460716094a742a797a49783b273a24387b284b243b2b3824382a37264814281406176217321946074607160a2b794a797a4ba749783b27387b284b2b38264814281b2718761406176217321946074607120) = box23791_13_gram59_run64 :=
  run_from_eq row23791Orientation.signs 32 52 0x90a7a097a09697a490a4a6939783908387b2a382a372a072a842a281428174614061a84194a0649094609840a64074a994a7a89697a4a194a094a6749783b27387b284b2b382a172a0726481428174614061732164909460716094a742a797a49783b273a24387b284b243b2b3824382a37264814281406176217321946074607160a2b794a797a4ba749783b27387b284b2b38264814281b2718761406176217321946074607120 box23791_13_gram59_run0_eq (run_from_eq row23791Orientation.signs 32 20 0x90a7a097a09697a490a4a6939783908387b2a382a372a072a842a281428174614061a84194a0649094609840a64074a994a7a89697a4a194a094a6749783b27387b284b2b382a172a0726481428174614061732164909460716094a742a797a49783b273a24387b2 box23791_13_gram59_run32_eq (box23791_13_gram59_run64_eq))

def box23791_13_gram59 : Tree 12 := .close 84 0x90a7a097a09697a490a4a6939783908387b2a382a372a072a842a281428174614061a84194a0649094609840a64074a994a7a89697a4a194a094a6749783b27387b284b2b382a172a0726481428174614061732164909460716094a742a797a49783b273a24387b284b243b2b3824382a37264814281406176217321946074607160a2b794a797a4ba749783b27387b284b2b38264814281b2718761406176217321946074607120
private theorem box23791_13_gram59_checked : box23791_13_gram59.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram58_left = true :=
  Tree.checkToFrom_close_eq box23791_13_gram59_run (by decide +kernel)

private def box23791_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram58_right.bind (run row23791Orientation.signs 32 0xa064a6936493946343b2b382a372a072a342648142814061a641432194a0649094a742a79783b273a24387b284b243b2b3827382a372a172a0726481428187617461406142a7b273a24387b284b243b2b38273824382a37264814281b2717321976074607160a276b18487b284b2b182b27176217120))).map Grid.toRows)
private def box23791_13_gram60_run0 : Option (Grid 12) := box23791_13_gram60_run0Rows.map Grid.ofRows
private theorem box23791_13_gram60_run0_eq : (box23791_13_gram58_right.bind (run row23791Orientation.signs 32 0xa064a6936493946343b2b382a372a072a342648142814061a641432194a0649094a742a79783b273a24387b284b243b2b3827382a372a172a0726481428187617461406142a7b273a24387b284b243b2b38273824382a37264814281b2717321976074607160a276b18487b284b2b182b27176217120)) = box23791_13_gram60_run0 := by decide +kernel

private def box23791_13_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram60_run0.bind (run row23791Orientation.signs 27 0xa064a6936493946343b2b382a372a072a342648142814061a641432194a0649094a742a79783b273a24387b284b243b2b3827382a372))).map Grid.toRows)
private def box23791_13_gram60_run32 : Option (Grid 12) := box23791_13_gram60_run32Rows.map Grid.ofRows
private theorem box23791_13_gram60_run32_eq : (box23791_13_gram60_run0.bind (run row23791Orientation.signs 27 0xa064a6936493946343b2b382a372a072a342648142814061a641432194a0649094a742a79783b273a24387b284b243b2b3827382a372)) = box23791_13_gram60_run32 := by decide +kernel

private theorem box23791_13_gram60_run : box23791_13_gram58_right.bind (run row23791Orientation.signs 59 0xa064a6936493946343b2b382a372a072a342648142814061a641432194a0649094a742a79783b273a24387b284b243b2b3827382a372a172a0726481428187617461406142a7b273a24387b284b243b2b38273824382a37264814281b2717321976074607160a276b18487b284b2b182b27176217120) = box23791_13_gram60_run32 :=
  run_from_eq row23791Orientation.signs 32 27 0xa064a6936493946343b2b382a372a072a342648142814061a641432194a0649094a742a79783b273a24387b284b243b2b3827382a372a172a0726481428187617461406142a7b273a24387b284b243b2b38273824382a37264814281b2717321976074607160a276b18487b284b2b182b27176217120 box23791_13_gram60_run0_eq (box23791_13_gram60_run32_eq)

def box23791_13_gram60 : Tree 12 := .close 59 0xa064a6936493946343b2b382a372a072a342648142814061a641432194a0649094a742a79783b273a24387b284b243b2b3827382a372a172a0726481428187617461406142a7b273a24387b284b243b2b38273824382a37264814281b2717321976074607160a276b18487b284b2b182b27176217120
private theorem box23791_13_gram60_checked : box23791_13_gram60.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram58_right = true :=
  Tree.checkToFrom_close_eq box23791_13_gram60_run (by decide +kernel)

def box23791_13_gram58 : Tree 12 := .split 58 0xb18484b2b182648142814061b27384b2b38264814281b27384b2b382428182619083b27384b2b38281324281826180619186b27384b2b3828132803242818261b27384b2b382813242818261b2739863b3828132b271826176216321b18463526152605281328261842173215021732071203210 0 7 (177858997906808) box23791_13_gram59 box23791_13_gram60
private theorem box23791_13_gram58_checked : box23791_13_gram58.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram56_right = true :=
  Tree.checkToFrom_split_eq box23791_13_gram58_run box23791_13_gram58_left_eq box23791_13_gram58_right_eq box23791_13_gram59_checked box23791_13_gram60_checked

def box23791_13_gram56 : Tree 12 := .split 11 0x813282617621813282617160b1848132762184217120 1 2 (74949481568753) box23791_13_gram57 box23791_13_gram58
private theorem box23791_13_gram56_checked : box23791_13_gram56.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram55_left = true :=
  Tree.checkToFrom_split_eq box23791_13_gram56_run box23791_13_gram56_left_eq box23791_13_gram56_right_eq box23791_13_gram57_checked box23791_13_gram58_checked

private def box23791_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram55_right.bind (run row23791Orientation.signs 13 0xb287813287618261813282617621716061758132762173207120))).map Grid.toRows)
private def box23791_13_gram61_run0 : Option (Grid 12) := box23791_13_gram61_run0Rows.map Grid.ofRows
private theorem box23791_13_gram61_run0_eq : (box23791_13_gram55_right.bind (run row23791Orientation.signs 13 0xb287813287618261813282617621716061758132762173207120)) = box23791_13_gram61_run0 := by decide +kernel

private theorem box23791_13_gram61_run : box23791_13_gram55_right.bind (run row23791Orientation.signs 13 0xb287813287618261813282617621716061758132762173207120) = box23791_13_gram61_run0 :=
  box23791_13_gram61_run0_eq

private def box23791_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram61_run0 0 0 1 2 (74949481568753) false).map Grid.toRows)
private def box23791_13_gram61_left : Option (Grid 12) := box23791_13_gram61_leftRows.map Grid.ofRows
private theorem box23791_13_gram61_left_eq : splitChild? row23791Orientation.signs box23791_13_gram61_run0 0 0 1 2 (74949481568753) false = box23791_13_gram61_left := by decide +kernel

private def box23791_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram61_run0 0 0 1 2 (74949481568753) true).map Grid.toRows)
private def box23791_13_gram61_right : Option (Grid 12) := box23791_13_gram61_rightRows.map Grid.ofRows
private theorem box23791_13_gram61_right_eq : splitChild? row23791Orientation.signs box23791_13_gram61_run0 0 0 1 2 (74949481568753) true = box23791_13_gram61_right := by decide +kernel

private def box23791_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram61_left.bind (run row23791Orientation.signs 24 0xb287b28387b2b372872173217160216082b7b273b382b372735260528132876182613251762173215321502171206120))).map Grid.toRows)
private def box23791_13_gram62_run0 : Option (Grid 12) := box23791_13_gram62_run0Rows.map Grid.ofRows
private theorem box23791_13_gram62_run0_eq : (box23791_13_gram61_left.bind (run row23791Orientation.signs 24 0xb287b28387b2b372872173217160216082b7b273b382b372735260528132876182613251762173215321502171206120)) = box23791_13_gram62_run0 := by decide +kernel

private theorem box23791_13_gram62_run : box23791_13_gram61_left.bind (run row23791Orientation.signs 24 0xb287b28387b2b372872173217160216082b7b273b382b372735260528132876182613251762173215321502171206120) = box23791_13_gram62_run0 :=
  box23791_13_gram62_run0_eq

def box23791_13_gram62 : Tree 12 := .close 24 0xb287b28387b2b372872173217160216082b7b273b382b372735260528132876182613251762173215321502171206120
private theorem box23791_13_gram62_checked : box23791_13_gram62.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram61_left = true :=
  Tree.checkToFrom_close_eq box23791_13_gram62_run (by decide +kernel)

private def box23791_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram61_right.bind (run row23791Orientation.signs 22 0x82b7872182b78132872182b78721716082b78132876182617621716061526052813282617621502171203210))).map Grid.toRows)
private def box23791_13_gram63_run0 : Option (Grid 12) := box23791_13_gram63_run0Rows.map Grid.ofRows
private theorem box23791_13_gram63_run0_eq : (box23791_13_gram61_right.bind (run row23791Orientation.signs 22 0x82b7872182b78132872182b78721716082b78132876182617621716061526052813282617621502171203210)) = box23791_13_gram63_run0 := by decide +kernel

private theorem box23791_13_gram63_run : box23791_13_gram61_right.bind (run row23791Orientation.signs 22 0x82b7872182b78132872182b78721716082b78132876182617621716061526052813282617621502171203210) = box23791_13_gram63_run0 :=
  box23791_13_gram63_run0_eq

def box23791_13_gram63 : Tree 12 := .close 22 0x82b7872182b78132872182b78721716082b78132876182617621716061526052813282617621502171203210
private theorem box23791_13_gram63_checked : box23791_13_gram63.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram61_right = true :=
  Tree.checkToFrom_close_eq box23791_13_gram63_run (by decide +kernel)

def box23791_13_gram61 : Tree 12 := .split 13 0xb287813287618261813282617621716061758132762173207120 1 2 (74949481568753) box23791_13_gram62 box23791_13_gram63
private theorem box23791_13_gram61_checked : box23791_13_gram61.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram55_right = true :=
  Tree.checkToFrom_split_eq box23791_13_gram61_run box23791_13_gram61_left_eq box23791_13_gram61_right_eq box23791_13_gram62_checked box23791_13_gram63_checked

def box23791_13_gram55 : Tree 12 := .split 10 0xb287216032106152605250212160605250214210 0 7 (188225993883063) box23791_13_gram56 box23791_13_gram61
theorem box23791_13_gram55_checked : box23791_13_gram55.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram54_left = true :=
  Tree.checkToFrom_split_eq box23791_13_gram55_run box23791_13_gram55_left_eq box23791_13_gram55_right_eq box23791_13_gram56_checked box23791_13_gram61_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
