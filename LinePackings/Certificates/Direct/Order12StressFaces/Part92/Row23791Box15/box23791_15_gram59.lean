module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box15.Bounds

/-! # Gram checks for row 23791 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23791_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram45_right.bind (run row23791Orientation.signs 32 0x826180614251b182813264815481b281428182618532813282613210615260528132826153215021213032102130321061528132826121303210813282612130321061528132213032102130321021303210))).map Grid.toRows)
private def box23791_15_gram59_run0 : Option (Grid 12) := box23791_15_gram59_run0Rows.map Grid.ofRows
private theorem box23791_15_gram59_run0_eq : (box23791_15_gram45_right.bind (run row23791Orientation.signs 32 0x826180614251b182813264815481b281428182618532813282613210615260528132826153215021213032102130321061528132826121303210813282612130321061528132213032102130321021303210)) = box23791_15_gram59_run0 := by decide +kernel

private def box23791_15_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram59_run0.bind (run row23791Orientation.signs 9 0x826180614251b182813264815481b2814281))).map Grid.toRows)
private def box23791_15_gram59_run32 : Option (Grid 12) := box23791_15_gram59_run32Rows.map Grid.ofRows
private theorem box23791_15_gram59_run32_eq : (box23791_15_gram59_run0.bind (run row23791Orientation.signs 9 0x826180614251b182813264815481b2814281)) = box23791_15_gram59_run32 := by decide +kernel

private theorem box23791_15_gram59_run : box23791_15_gram45_right.bind (run row23791Orientation.signs 41 0x826180614251b182813264815481b281428182618532813282613210615260528132826153215021213032102130321061528132826121303210813282612130321061528132213032102130321021303210) = box23791_15_gram59_run32 :=
  run_from_eq row23791Orientation.signs 32 9 0x826180614251b182813264815481b281428182618532813282613210615260528132826153215021213032102130321061528132826121303210813282612130321061528132213032102130321021303210 box23791_15_gram59_run0_eq (box23791_15_gram59_run32_eq)

private def box23791_15_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram59_run32 0 0 0 7 (148287733874140) false).map Grid.toRows)
private def box23791_15_gram59_left : Option (Grid 12) := box23791_15_gram59_leftRows.map Grid.ofRows
private theorem box23791_15_gram59_left_eq : splitChild? row23791Orientation.signs box23791_15_gram59_run32 0 0 0 7 (148287733874140) false = box23791_15_gram59_left := by decide +kernel

private def box23791_15_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram59_run32 0 0 0 7 (148287733874140) true).map Grid.toRows)
private def box23791_15_gram59_right : Option (Grid 12) := box23791_15_gram59_rightRows.map Grid.ofRows
private theorem box23791_15_gram59_right_eq : splitChild? row23791Orientation.signs box23791_15_gram59_run32 0 0 0 7 (148287733874140) true = box23791_15_gram59_right := by decide +kernel

private theorem box23791_15_gram60_run : box23791_15_gram59_left.bind (run row23791Orientation.signs 0 0x0) = box23791_15_gram59_left :=
  run_from_zero row23791Orientation.signs 0 box23791_15_gram59_left

private def box23791_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram59_left 0 0 0 7 (138052546578257) false).map Grid.toRows)
private def box23791_15_gram60_left : Option (Grid 12) := box23791_15_gram60_leftRows.map Grid.ofRows
private theorem box23791_15_gram60_left_eq : splitChild? row23791Orientation.signs box23791_15_gram59_left 0 0 0 7 (138052546578257) false = box23791_15_gram60_left := by decide +kernel

private def box23791_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram59_left 0 0 0 7 (138052546578257) true).map Grid.toRows)
private def box23791_15_gram60_right : Option (Grid 12) := box23791_15_gram60_rightRows.map Grid.ofRows
private theorem box23791_15_gram60_right_eq : splitChild? row23791Orientation.signs box23791_15_gram59_left 0 0 0 7 (138052546578257) true = box23791_15_gram60_right := by decide +kernel

private theorem box23791_15_gram61_run : box23791_15_gram60_left.bind (run row23791Orientation.signs 0 0x0) = box23791_15_gram60_left :=
  run_from_zero row23791Orientation.signs 0 box23791_15_gram60_left

private def box23791_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram60_left 0 0 1 2 (98583023166304) false).map Grid.toRows)
private def box23791_15_gram61_left : Option (Grid 12) := box23791_15_gram61_leftRows.map Grid.ofRows
private theorem box23791_15_gram61_left_eq : splitChild? row23791Orientation.signs box23791_15_gram60_left 0 0 1 2 (98583023166304) false = box23791_15_gram61_left := by decide +kernel

private def box23791_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram60_left 0 0 1 2 (98583023166304) true).map Grid.toRows)
private def box23791_15_gram61_right : Option (Grid 12) := box23791_15_gram61_rightRows.map Grid.ofRows
private theorem box23791_15_gram61_right_eq : splitChild? row23791Orientation.signs box23791_15_gram60_left 0 0 1 2 (98583023166304) true = box23791_15_gram61_right := by decide +kernel

private def box23791_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram61_left.bind (run row23791Orientation.signs 32 0x74a994a7948697a484b294817481648142816490948094a79186b273975384b2b382428195869083b27384b2b3828261806174514251b273b382b273b382873285328132548182618421b2739863b3826352615260528532753281328032b2718261732153215021732071203210))).map Grid.toRows)
private def box23791_15_gram62_run0 : Option (Grid 12) := box23791_15_gram62_run0Rows.map Grid.ofRows
private theorem box23791_15_gram62_run0_eq : (box23791_15_gram61_left.bind (run row23791Orientation.signs 32 0x74a994a7948697a484b294817481648142816490948094a79186b273975384b2b382428195869083b27384b2b3828261806174514251b273b382b273b382873285328132548182618421b2739863b3826352615260528532753281328032b2718261732153215021732071203210)) = box23791_15_gram62_run0 := by decide +kernel

private def box23791_15_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram62_run0.bind (run row23791Orientation.signs 23 0x74a994a7948697a484b294817481648142816490948094a79186b273975384b2b382428195869083b27384b2b382))).map Grid.toRows)
private def box23791_15_gram62_run32 : Option (Grid 12) := box23791_15_gram62_run32Rows.map Grid.ofRows
private theorem box23791_15_gram62_run32_eq : (box23791_15_gram62_run0.bind (run row23791Orientation.signs 23 0x74a994a7948697a484b294817481648142816490948094a79186b273975384b2b382428195869083b27384b2b382)) = box23791_15_gram62_run32 := by decide +kernel

private theorem box23791_15_gram62_run : box23791_15_gram61_left.bind (run row23791Orientation.signs 55 0x74a994a7948697a484b294817481648142816490948094a79186b273975384b2b382428195869083b27384b2b3828261806174514251b273b382b273b382873285328132548182618421b2739863b3826352615260528532753281328032b2718261732153215021732071203210) = box23791_15_gram62_run32 :=
  run_from_eq row23791Orientation.signs 32 23 0x74a994a7948697a484b294817481648142816490948094a79186b273975384b2b382428195869083b27384b2b3828261806174514251b273b382b273b382873285328132548182618421b2739863b3826352615260528532753281328032b2718261732153215021732071203210 box23791_15_gram62_run0_eq (box23791_15_gram62_run32_eq)

def box23791_15_gram62 : Tree 12 := .close 55 0x74a994a7948697a484b294817481648142816490948094a79186b273975384b2b382428195869083b27384b2b3828261806174514251b273b382b273b382873285328132548182618421b2739863b3826352615260528532753281328032b2718261732153215021732071203210
private theorem box23791_15_gram62_checked : box23791_15_gram62.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram61_left = true :=
  Tree.checkToFrom_close_eq box23791_15_gram62_run (by decide +kernel)

private def box23791_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram61_right.bind (run row23791Orientation.signs 32 0x81b4b1828461642164a0a690a0b7a0769083b273b073a692b3828261806142514051923154907620321094a7a2979586918692839083b27398639753b382a072635261526052853281328261806174517321532150212130712032109586b2739863b382635261526052853275328132b27182617321532150212130732071203210))).map Grid.toRows)
private def box23791_15_gram63_run0 : Option (Grid 12) := box23791_15_gram63_run0Rows.map Grid.ofRows
private theorem box23791_15_gram63_run0_eq : (box23791_15_gram61_right.bind (run row23791Orientation.signs 32 0x81b4b1828461642164a0a690a0b7a0769083b273b073a692b3828261806142514051923154907620321094a7a2979586918692839083b27398639753b382a072635261526052853281328261806174517321532150212130712032109586b2739863b382635261526052853275328132b27182617321532150212130732071203210)) = box23791_15_gram63_run0 := by decide +kernel

private def box23791_15_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram63_run0.bind (run row23791Orientation.signs 32 0x81b4b1828461642164a0a690a0b7a0769083b273b073a692b3828261806142514051923154907620321094a7a2979586918692839083b27398639753b382a0726352))).map Grid.toRows)
private def box23791_15_gram63_run32 : Option (Grid 12) := box23791_15_gram63_run32Rows.map Grid.ofRows
private theorem box23791_15_gram63_run32_eq : (box23791_15_gram63_run0.bind (run row23791Orientation.signs 32 0x81b4b1828461642164a0a690a0b7a0769083b273b073a692b3828261806142514051923154907620321094a7a2979586918692839083b27398639753b382a0726352)) = box23791_15_gram63_run32 := by decide +kernel

private def box23791_15_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram63_run32.bind (run row23791Orientation.signs 1 0x81b4))).map Grid.toRows)
private def box23791_15_gram63_run64 : Option (Grid 12) := box23791_15_gram63_run64Rows.map Grid.ofRows
private theorem box23791_15_gram63_run64_eq : (box23791_15_gram63_run32.bind (run row23791Orientation.signs 1 0x81b4)) = box23791_15_gram63_run64 := by decide +kernel

private theorem box23791_15_gram63_run : box23791_15_gram61_right.bind (run row23791Orientation.signs 65 0x81b4b1828461642164a0a690a0b7a0769083b273b073a692b3828261806142514051923154907620321094a7a2979586918692839083b27398639753b382a072635261526052853281328261806174517321532150212130712032109586b2739863b382635261526052853275328132b27182617321532150212130732071203210) = box23791_15_gram63_run64 :=
  run_from_eq row23791Orientation.signs 32 33 0x81b4b1828461642164a0a690a0b7a0769083b273b073a692b3828261806142514051923154907620321094a7a2979586918692839083b27398639753b382a072635261526052853281328261806174517321532150212130712032109586b2739863b382635261526052853275328132b27182617321532150212130732071203210 box23791_15_gram63_run0_eq (run_from_eq row23791Orientation.signs 32 1 0x81b4b1828461642164a0a690a0b7a0769083b273b073a692b3828261806142514051923154907620321094a7a2979586918692839083b27398639753b382a0726352 box23791_15_gram63_run32_eq (box23791_15_gram63_run64_eq))

def box23791_15_gram63 : Tree 12 := .close 65 0x81b4b1828461642164a0a690a0b7a0769083b273b073a692b3828261806142514051923154907620321094a7a2979586918692839083b27398639753b382a072635261526052853281328261806174517321532150212130712032109586b2739863b382635261526052853275328132b27182617321532150212130732071203210
private theorem box23791_15_gram63_checked : box23791_15_gram63.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram61_right = true :=
  Tree.checkToFrom_close_eq box23791_15_gram63_run (by decide +kernel)

def box23791_15_gram61 : Tree 12 := .split 0 0x0 1 2 (98583023166304) box23791_15_gram62 box23791_15_gram63
private theorem box23791_15_gram61_checked : box23791_15_gram61.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram60_left = true :=
  Tree.checkToFrom_split_eq box23791_15_gram61_run box23791_15_gram61_left_eq box23791_15_gram61_right_eq box23791_15_gram62_checked box23791_15_gram63_checked

private theorem box23791_15_gram64_run : box23791_15_gram60_right.bind (run row23791Orientation.signs 0 0x0) = box23791_15_gram60_right :=
  run_from_zero row23791Orientation.signs 0 box23791_15_gram60_right

private def box23791_15_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram60_right 0 0 1 2 (98583023166304) false).map Grid.toRows)
private def box23791_15_gram64_left : Option (Grid 12) := box23791_15_gram64_leftRows.map Grid.ofRows
private theorem box23791_15_gram64_left_eq : splitChild? row23791Orientation.signs box23791_15_gram60_right 0 0 1 2 (98583023166304) false = box23791_15_gram64_left := by decide +kernel

private def box23791_15_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram60_right 0 0 1 2 (98583023166304) true).map Grid.toRows)
private def box23791_15_gram64_right : Option (Grid 12) := box23791_15_gram64_rightRows.map Grid.ofRows
private theorem box23791_15_gram64_right_eq : splitChild? row23791Orientation.signs box23791_15_gram60_right 0 0 1 2 (98583023166304) true = box23791_15_gram64_right := by decide +kernel

private def box23791_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram64_left.bind (run row23791Orientation.signs 32 0x429894a797a4928384b274814281943194a7b273975384b243b2b382428182617451b27384b2b382916287328132826195869283b2739863b38263526152853275328132b27182614251842173215321732071203210))).map Grid.toRows)
private def box23791_15_gram65_run0 : Option (Grid 12) := box23791_15_gram65_run0Rows.map Grid.ofRows
private theorem box23791_15_gram65_run0_eq : (box23791_15_gram64_left.bind (run row23791Orientation.signs 32 0x429894a797a4928384b274814281943194a7b273975384b243b2b382428182617451b27384b2b382916287328132826195869283b2739863b38263526152853275328132b27182614251842173215321732071203210)) = box23791_15_gram65_run0 := by decide +kernel

private def box23791_15_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram65_run0.bind (run row23791Orientation.signs 11 0x429894a797a4928384b274814281943194a7b2739753))).map Grid.toRows)
private def box23791_15_gram65_run32 : Option (Grid 12) := box23791_15_gram65_run32Rows.map Grid.ofRows
private theorem box23791_15_gram65_run32_eq : (box23791_15_gram65_run0.bind (run row23791Orientation.signs 11 0x429894a797a4928384b274814281943194a7b2739753)) = box23791_15_gram65_run32 := by decide +kernel

private theorem box23791_15_gram65_run : box23791_15_gram64_left.bind (run row23791Orientation.signs 43 0x429894a797a4928384b274814281943194a7b273975384b243b2b382428182617451b27384b2b382916287328132826195869283b2739863b38263526152853275328132b27182614251842173215321732071203210) = box23791_15_gram65_run32 :=
  run_from_eq row23791Orientation.signs 32 11 0x429894a797a4928384b274814281943194a7b273975384b243b2b382428182617451b27384b2b382916287328132826195869283b2739863b38263526152853275328132b27182614251842173215321732071203210 box23791_15_gram65_run0_eq (box23791_15_gram65_run32_eq)

def box23791_15_gram65 : Tree 12 := .close 43 0x429894a797a4928384b274814281943194a7b273975384b243b2b382428182617451b27384b2b382916287328132826195869283b2739863b38263526152853275328132b27182614251842173215321732071203210
private theorem box23791_15_gram65_checked : box23791_15_gram65.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram64_left = true :=
  Tree.checkToFrom_close_eq box23791_15_gram65_run (by decide +kernel)

private def box23791_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram64_right.bind (run row23791Orientation.signs 32 0x61a7a697a1b471b497a4b164975394b2ba92b982b182648142818261745164905490b98094a7a2979586b98392839083b273b0739863975384b2b382b082635261528532753281328032b681826180617451425176218421732153212130712032109586b2739863b3826352615260528532753281325481b271826185217321532150212130732071203210))).map Grid.toRows)
private def box23791_15_gram66_run0 : Option (Grid 12) := box23791_15_gram66_run0Rows.map Grid.ofRows
private theorem box23791_15_gram66_run0_eq : (box23791_15_gram64_right.bind (run row23791Orientation.signs 32 0x61a7a697a1b471b497a4b164975394b2ba92b982b182648142818261745164905490b98094a7a2979586b98392839083b273b0739863975384b2b382b082635261528532753281328032b681826180617451425176218421732153212130712032109586b2739863b3826352615260528532753281325481b271826185217321532150212130732071203210)) = box23791_15_gram66_run0 := by decide +kernel

private def box23791_15_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram66_run0.bind (run row23791Orientation.signs 32 0x61a7a697a1b471b497a4b164975394b2ba92b982b182648142818261745164905490b98094a7a2979586b98392839083b273b0739863975384b2b382b082635261528532753281328032b681))).map Grid.toRows)
private def box23791_15_gram66_run32 : Option (Grid 12) := box23791_15_gram66_run32Rows.map Grid.ofRows
private theorem box23791_15_gram66_run32_eq : (box23791_15_gram66_run0.bind (run row23791Orientation.signs 32 0x61a7a697a1b471b497a4b164975394b2ba92b982b182648142818261745164905490b98094a7a2979586b98392839083b273b0739863975384b2b382b082635261528532753281328032b681)) = box23791_15_gram66_run32 := by decide +kernel

private def box23791_15_gram66_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram66_run32.bind (run row23791Orientation.signs 6 0x61a7a697a1b471b497a4b164))).map Grid.toRows)
private def box23791_15_gram66_run64 : Option (Grid 12) := box23791_15_gram66_run64Rows.map Grid.ofRows
private theorem box23791_15_gram66_run64_eq : (box23791_15_gram66_run32.bind (run row23791Orientation.signs 6 0x61a7a697a1b471b497a4b164)) = box23791_15_gram66_run64 := by decide +kernel

private theorem box23791_15_gram66_run : box23791_15_gram64_right.bind (run row23791Orientation.signs 70 0x61a7a697a1b471b497a4b164975394b2ba92b982b182648142818261745164905490b98094a7a2979586b98392839083b273b0739863975384b2b382b082635261528532753281328032b681826180617451425176218421732153212130712032109586b2739863b3826352615260528532753281325481b271826185217321532150212130732071203210) = box23791_15_gram66_run64 :=
  run_from_eq row23791Orientation.signs 32 38 0x61a7a697a1b471b497a4b164975394b2ba92b982b182648142818261745164905490b98094a7a2979586b98392839083b273b0739863975384b2b382b082635261528532753281328032b681826180617451425176218421732153212130712032109586b2739863b3826352615260528532753281325481b271826185217321532150212130732071203210 box23791_15_gram66_run0_eq (run_from_eq row23791Orientation.signs 32 6 0x61a7a697a1b471b497a4b164975394b2ba92b982b182648142818261745164905490b98094a7a2979586b98392839083b273b0739863975384b2b382b082635261528532753281328032b681 box23791_15_gram66_run32_eq (box23791_15_gram66_run64_eq))

def box23791_15_gram66 : Tree 12 := .close 70 0x61a7a697a1b471b497a4b164975394b2ba92b982b182648142818261745164905490b98094a7a2979586b98392839083b273b0739863975384b2b382b082635261528532753281328032b681826180617451425176218421732153212130712032109586b2739863b3826352615260528532753281325481b271826185217321532150212130732071203210
private theorem box23791_15_gram66_checked : box23791_15_gram66.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram64_right = true :=
  Tree.checkToFrom_close_eq box23791_15_gram66_run (by decide +kernel)

def box23791_15_gram64 : Tree 12 := .split 0 0x0 1 2 (98583023166304) box23791_15_gram65 box23791_15_gram66
private theorem box23791_15_gram64_checked : box23791_15_gram64.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram60_right = true :=
  Tree.checkToFrom_split_eq box23791_15_gram64_run box23791_15_gram64_left_eq box23791_15_gram64_right_eq box23791_15_gram65_checked box23791_15_gram66_checked

def box23791_15_gram60 : Tree 12 := .split 0 0x0 0 7 (138052546578257) box23791_15_gram61 box23791_15_gram64
private theorem box23791_15_gram60_checked : box23791_15_gram60.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram59_left = true :=
  Tree.checkToFrom_split_eq box23791_15_gram60_run box23791_15_gram60_left_eq box23791_15_gram60_right_eq box23791_15_gram61_checked box23791_15_gram64_checked

private def box23791_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram59_right.bind (run row23791Orientation.signs 21 0xb273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b382b2718421732173207120))).map Grid.toRows)
private def box23791_15_gram67_run0 : Option (Grid 12) := box23791_15_gram67_run0Rows.map Grid.ofRows
private theorem box23791_15_gram67_run0_eq : (box23791_15_gram59_right.bind (run row23791Orientation.signs 21 0xb273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b382b2718421732173207120)) = box23791_15_gram67_run0 := by decide +kernel

private theorem box23791_15_gram67_run : box23791_15_gram59_right.bind (run row23791Orientation.signs 21 0xb273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b382b2718421732173207120) = box23791_15_gram67_run0 :=
  box23791_15_gram67_run0_eq

private def box23791_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram67_run0 0 0 0 7 (158522921170023) false).map Grid.toRows)
private def box23791_15_gram67_left : Option (Grid 12) := box23791_15_gram67_leftRows.map Grid.ofRows
private theorem box23791_15_gram67_left_eq : splitChild? row23791Orientation.signs box23791_15_gram67_run0 0 0 0 7 (158522921170023) false = box23791_15_gram67_left := by decide +kernel

private def box23791_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram67_run0 0 0 0 7 (158522921170023) true).map Grid.toRows)
private def box23791_15_gram67_right : Option (Grid 12) := box23791_15_gram67_rightRows.map Grid.ofRows
private theorem box23791_15_gram67_right_eq : splitChild? row23791Orientation.signs box23791_15_gram67_run0 0 0 0 7 (158522921170023) true = box23791_15_gram67_right := by decide +kernel

private def box23791_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram67_left.bind (run row23791Orientation.signs 32 0x74a994a797a4746140616490946074a994a797a46481746140616490946094a797a484b264814281746140616490946094a797a484b27481648142814061946094a797a4b27384b2b3827481648142814061946094a797a4b27384b2b3827481648142814061946094a797a4b27384b2b38274816481428140619460b27384b2b382648142814061b27384b2b38264814281b27384b2b3824281b27384b2b382b2739753b382873275328721762173217120))).map Grid.toRows)
private def box23791_15_gram68_run0 : Option (Grid 12) := box23791_15_gram68_run0Rows.map Grid.ofRows
private theorem box23791_15_gram68_run0_eq : (box23791_15_gram67_left.bind (run row23791Orientation.signs 32 0x74a994a797a4746140616490946074a994a797a46481746140616490946094a797a484b264814281746140616490946094a797a484b27481648142814061946094a797a4b27384b2b3827481648142814061946094a797a4b27384b2b3827481648142814061946094a797a4b27384b2b38274816481428140619460b27384b2b382648142814061b27384b2b38264814281b27384b2b3824281b27384b2b382b2739753b382873275328721762173217120)) = box23791_15_gram68_run0 := by decide +kernel

private def box23791_15_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram68_run0.bind (run row23791Orientation.signs 32 0x74a994a797a4746140616490946074a994a797a46481746140616490946094a797a484b264814281746140616490946094a797a484b27481648142814061946094a797a4b27384b2b3827481648142814061946094a797a4b27384b2b3827481648142814061946094a797a4b27384b2b382))).map Grid.toRows)
private def box23791_15_gram68_run32 : Option (Grid 12) := box23791_15_gram68_run32Rows.map Grid.ofRows
private theorem box23791_15_gram68_run32_eq : (box23791_15_gram68_run0.bind (run row23791Orientation.signs 32 0x74a994a797a4746140616490946074a994a797a46481746140616490946094a797a484b264814281746140616490946094a797a484b27481648142814061946094a797a4b27384b2b3827481648142814061946094a797a4b27384b2b3827481648142814061946094a797a4b27384b2b382)) = box23791_15_gram68_run32 := by decide +kernel

private def box23791_15_gram68_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram68_run32.bind (run row23791Orientation.signs 25 0x74a994a797a4746140616490946074a994a797a46481746140616490946094a797a484b264814281746140616490946094a7))).map Grid.toRows)
private def box23791_15_gram68_run64 : Option (Grid 12) := box23791_15_gram68_run64Rows.map Grid.ofRows
private theorem box23791_15_gram68_run64_eq : (box23791_15_gram68_run32.bind (run row23791Orientation.signs 25 0x74a994a797a4746140616490946074a994a797a46481746140616490946094a797a484b264814281746140616490946094a7)) = box23791_15_gram68_run64 := by decide +kernel

private theorem box23791_15_gram68_run : box23791_15_gram67_left.bind (run row23791Orientation.signs 89 0x74a994a797a4746140616490946074a994a797a46481746140616490946094a797a484b264814281746140616490946094a797a484b27481648142814061946094a797a4b27384b2b3827481648142814061946094a797a4b27384b2b3827481648142814061946094a797a4b27384b2b38274816481428140619460b27384b2b382648142814061b27384b2b38264814281b27384b2b3824281b27384b2b382b2739753b382873275328721762173217120) = box23791_15_gram68_run64 :=
  run_from_eq row23791Orientation.signs 32 57 0x74a994a797a4746140616490946074a994a797a46481746140616490946094a797a484b264814281746140616490946094a797a484b27481648142814061946094a797a4b27384b2b3827481648142814061946094a797a4b27384b2b3827481648142814061946094a797a4b27384b2b38274816481428140619460b27384b2b382648142814061b27384b2b38264814281b27384b2b3824281b27384b2b382b2739753b382873275328721762173217120 box23791_15_gram68_run0_eq (run_from_eq row23791Orientation.signs 32 25 0x74a994a797a4746140616490946074a994a797a46481746140616490946094a797a484b264814281746140616490946094a797a484b27481648142814061946094a797a4b27384b2b3827481648142814061946094a797a4b27384b2b3827481648142814061946094a797a4b27384b2b382 box23791_15_gram68_run32_eq (box23791_15_gram68_run64_eq))

private def box23791_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram68_run64 0 0 1 2 (98583023166304) false).map Grid.toRows)
private def box23791_15_gram68_left : Option (Grid 12) := box23791_15_gram68_leftRows.map Grid.ofRows
private theorem box23791_15_gram68_left_eq : splitChild? row23791Orientation.signs box23791_15_gram68_run64 0 0 1 2 (98583023166304) false = box23791_15_gram68_left := by decide +kernel

private def box23791_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram68_run64 0 0 1 2 (98583023166304) true).map Grid.toRows)
private def box23791_15_gram68_right : Option (Grid 12) := box23791_15_gram68_rightRows.map Grid.ofRows
private theorem box23791_15_gram68_right_eq : splitChild? row23791Orientation.signs box23791_15_gram68_run64 0 0 1 2 (98583023166304) true = box23791_15_gram68_right := by decide +kernel

private def box23791_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram68_left.bind (run row23791Orientation.signs 1 0x4270))).map Grid.toRows)
private def box23791_15_gram69_run0 : Option (Grid 12) := box23791_15_gram69_run0Rows.map Grid.ofRows
private theorem box23791_15_gram69_run0_eq : (box23791_15_gram68_left.bind (run row23791Orientation.signs 1 0x4270)) = box23791_15_gram69_run0 := by decide +kernel

private theorem box23791_15_gram69_run : box23791_15_gram68_left.bind (run row23791Orientation.signs 1 0x4270) = box23791_15_gram69_run0 :=
  box23791_15_gram69_run0_eq

def box23791_15_gram69 : Tree 12 := .close 1 0x4270
private theorem box23791_15_gram69_checked : box23791_15_gram69.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram68_left = true :=
  Tree.checkToFrom_close_eq box23791_15_gram69_run (by decide +kernel)

private def box23791_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram68_right.bind (run row23791Orientation.signs 1 0x4270))).map Grid.toRows)
private def box23791_15_gram70_run0 : Option (Grid 12) := box23791_15_gram70_run0Rows.map Grid.ofRows
private theorem box23791_15_gram70_run0_eq : (box23791_15_gram68_right.bind (run row23791Orientation.signs 1 0x4270)) = box23791_15_gram70_run0 := by decide +kernel

private theorem box23791_15_gram70_run : box23791_15_gram68_right.bind (run row23791Orientation.signs 1 0x4270) = box23791_15_gram70_run0 :=
  box23791_15_gram70_run0_eq

def box23791_15_gram70 : Tree 12 := .close 1 0x4270
private theorem box23791_15_gram70_checked : box23791_15_gram70.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram68_right = true :=
  Tree.checkToFrom_close_eq box23791_15_gram70_run (by decide +kernel)

def box23791_15_gram68 : Tree 12 := .split 89 0x74a994a797a4746140616490946074a994a797a46481746140616490946094a797a484b264814281746140616490946094a797a484b27481648142814061946094a797a4b27384b2b3827481648142814061946094a797a4b27384b2b3827481648142814061946094a797a4b27384b2b38274816481428140619460b27384b2b382648142814061b27384b2b38264814281b27384b2b3824281b27384b2b382b2739753b382873275328721762173217120 1 2 (98583023166304) box23791_15_gram69 box23791_15_gram70
private theorem box23791_15_gram68_checked : box23791_15_gram68.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram67_left = true :=
  Tree.checkToFrom_split_eq box23791_15_gram68_run box23791_15_gram68_left_eq box23791_15_gram68_right_eq box23791_15_gram69_checked box23791_15_gram70_checked

private def box23791_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram67_right.bind (run row23791Orientation.signs 32 0x6481406184b264814281b27384b2b3824281b27384b2b3824281b27384b2b3824281b27384b2b3824281b27384b2b3824281b27384b2b382b273b3824281b27384b2b3824281b27384b2b382b2737320))).map Grid.toRows)
private def box23791_15_gram71_run0 : Option (Grid 12) := box23791_15_gram71_run0Rows.map Grid.ofRows
private theorem box23791_15_gram71_run0_eq : (box23791_15_gram67_right.bind (run row23791Orientation.signs 32 0x6481406184b264814281b27384b2b3824281b27384b2b3824281b27384b2b3824281b27384b2b3824281b27384b2b3824281b27384b2b382b273b3824281b27384b2b3824281b27384b2b382b2737320)) = box23791_15_gram71_run0 := by decide +kernel

private def box23791_15_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram71_run0.bind (run row23791Orientation.signs 8 0x6481406184b264814281b27384b2b382))).map Grid.toRows)
private def box23791_15_gram71_run32 : Option (Grid 12) := box23791_15_gram71_run32Rows.map Grid.ofRows
private theorem box23791_15_gram71_run32_eq : (box23791_15_gram71_run0.bind (run row23791Orientation.signs 8 0x6481406184b264814281b27384b2b382)) = box23791_15_gram71_run32 := by decide +kernel

private theorem box23791_15_gram71_run : box23791_15_gram67_right.bind (run row23791Orientation.signs 40 0x6481406184b264814281b27384b2b3824281b27384b2b3824281b27384b2b3824281b27384b2b3824281b27384b2b3824281b27384b2b382b273b3824281b27384b2b3824281b27384b2b382b2737320) = box23791_15_gram71_run32 :=
  run_from_eq row23791Orientation.signs 32 8 0x6481406184b264814281b27384b2b3824281b27384b2b3824281b27384b2b3824281b27384b2b3824281b27384b2b3824281b27384b2b382b273b3824281b27384b2b3824281b27384b2b382b2737320 box23791_15_gram71_run0_eq (box23791_15_gram71_run32_eq)

private def box23791_15_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram71_run32 0 0 1 2 (98583023166304) false).map Grid.toRows)
private def box23791_15_gram71_left : Option (Grid 12) := box23791_15_gram71_leftRows.map Grid.ofRows
private theorem box23791_15_gram71_left_eq : splitChild? row23791Orientation.signs box23791_15_gram71_run32 0 0 1 2 (98583023166304) false = box23791_15_gram71_left := by decide +kernel

private def box23791_15_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram71_run32 0 0 1 2 (98583023166304) true).map Grid.toRows)
private def box23791_15_gram71_right : Option (Grid 12) := box23791_15_gram71_rightRows.map Grid.ofRows
private theorem box23791_15_gram71_right_eq : splitChild? row23791Orientation.signs box23791_15_gram71_run32 0 0 1 2 (98583023166304) true = box23791_15_gram71_right := by decide +kernel

private def box23791_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram71_left.bind (run row23791Orientation.signs 31 0x87618741764164909480746074a994a797a490839863975384b2635261526052873275328132803242817461826140617621732153215021946071203210))).map Grid.toRows)
private def box23791_15_gram72_run0 : Option (Grid 12) := box23791_15_gram72_run0Rows.map Grid.ofRows
private theorem box23791_15_gram72_run0_eq : (box23791_15_gram71_left.bind (run row23791Orientation.signs 31 0x87618741764164909480746074a994a797a490839863975384b2635261526052873275328132803242817461826140617621732153215021946071203210)) = box23791_15_gram72_run0 := by decide +kernel

private theorem box23791_15_gram72_run : box23791_15_gram71_left.bind (run row23791Orientation.signs 31 0x87618741764164909480746074a994a797a490839863975384b2635261526052873275328132803242817461826140617621732153215021946071203210) = box23791_15_gram72_run0 :=
  box23791_15_gram72_run0_eq

def box23791_15_gram72 : Tree 12 := .close 31 0x87618741764164909480746074a994a797a490839863975384b2635261526052873275328132803242817461826140617621732153215021946071203210
private theorem box23791_15_gram72_checked : box23791_15_gram72.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram71_left = true :=
  Tree.checkToFrom_close_eq box23791_15_gram72_run (by decide +kernel)

private def box23791_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram71_right.bind (run row23791Orientation.signs 14 0x74a994a797a497839863635274618721762173215321946071203210))).map Grid.toRows)
private def box23791_15_gram73_run0 : Option (Grid 12) := box23791_15_gram73_run0Rows.map Grid.ofRows
private theorem box23791_15_gram73_run0_eq : (box23791_15_gram71_right.bind (run row23791Orientation.signs 14 0x74a994a797a497839863635274618721762173215321946071203210)) = box23791_15_gram73_run0 := by decide +kernel

private theorem box23791_15_gram73_run : box23791_15_gram71_right.bind (run row23791Orientation.signs 14 0x74a994a797a497839863635274618721762173215321946071203210) = box23791_15_gram73_run0 :=
  box23791_15_gram73_run0_eq

def box23791_15_gram73 : Tree 12 := .close 14 0x74a994a797a497839863635274618721762173215321946071203210
private theorem box23791_15_gram73_checked : box23791_15_gram73.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram71_right = true :=
  Tree.checkToFrom_close_eq box23791_15_gram73_run (by decide +kernel)

def box23791_15_gram71 : Tree 12 := .split 40 0x6481406184b264814281b27384b2b3824281b27384b2b3824281b27384b2b3824281b27384b2b3824281b27384b2b3824281b27384b2b382b273b3824281b27384b2b3824281b27384b2b382b2737320 1 2 (98583023166304) box23791_15_gram72 box23791_15_gram73
private theorem box23791_15_gram71_checked : box23791_15_gram71.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram67_right = true :=
  Tree.checkToFrom_split_eq box23791_15_gram71_run box23791_15_gram71_left_eq box23791_15_gram71_right_eq box23791_15_gram72_checked box23791_15_gram73_checked

def box23791_15_gram67 : Tree 12 := .split 21 0xb273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b382b2718421732173207120 0 7 (158522921170023) box23791_15_gram68 box23791_15_gram71
private theorem box23791_15_gram67_checked : box23791_15_gram67.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram59_right = true :=
  Tree.checkToFrom_split_eq box23791_15_gram67_run box23791_15_gram67_left_eq box23791_15_gram67_right_eq box23791_15_gram68_checked box23791_15_gram71_checked

def box23791_15_gram59 : Tree 12 := .split 41 0x826180614251b182813264815481b281428182618532813282613210615260528132826153215021213032102130321061528132826121303210813282612130321061528132213032102130321021303210 0 7 (148287733874140) box23791_15_gram60 box23791_15_gram67
theorem box23791_15_gram59_checked : box23791_15_gram59.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram45_right = true :=
  Tree.checkToFrom_split_eq box23791_15_gram59_run box23791_15_gram59_left_eq box23791_15_gram59_right_eq box23791_15_gram60_checked box23791_15_gram67_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
