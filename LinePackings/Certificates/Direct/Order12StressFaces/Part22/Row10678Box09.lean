module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10678 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10678_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10678Pattern row10678Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box10678_9_start : Option (Grid 12) := box10678_9_startRows.map Grid.ofRows
private theorem box10678_9_start_eq : (some (angleStart row10678Pattern row10678Cuts (207482242207841, 207851678114774))) = box10678_9_start := by decide +kernel

private def box10678_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_9_start.bind (run row10678Orientation.signs 12 0x321021303210213032102130321074ba9083439121303210))).map Grid.toRows)
private def box10678_9_gram0_run0 : Option (Grid 12) := box10678_9_gram0_run0Rows.map Grid.ofRows
private theorem box10678_9_gram0_run0_eq : (box10678_9_start.bind (run row10678Orientation.signs 12 0x321021303210213032102130321074ba9083439121303210)) = box10678_9_gram0_run0 := by decide +kernel

private theorem box10678_9_gram0_run : box10678_9_start.bind (run row10678Orientation.signs 12 0x321021303210213032102130321074ba9083439121303210) = box10678_9_gram0_run0 :=
  box10678_9_gram0_run0_eq

private def box10678_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_9_gram0_run0 0 0 4 7 (-100724898904025) false).map Grid.toRows)
private def box10678_9_gram0_left : Option (Grid 12) := box10678_9_gram0_leftRows.map Grid.ofRows
private theorem box10678_9_gram0_left_eq : splitChild? row10678Orientation.signs box10678_9_gram0_run0 0 0 4 7 (-100724898904025) false = box10678_9_gram0_left := by decide +kernel

private def box10678_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_9_gram0_run0 0 0 4 7 (-100724898904025) true).map Grid.toRows)
private def box10678_9_gram0_right : Option (Grid 12) := box10678_9_gram0_rightRows.map Grid.ofRows
private theorem box10678_9_gram0_right_eq : splitChild? row10678Orientation.signs box10678_9_gram0_run0 0 0 4 7 (-100724898904025) true = box10678_9_gram0_right := by decide +kernel

private def box10678_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_9_gram0_left.bind (run row10678Orientation.signs 32 0x7096907697b470b460b497849084b674b0545062b041403174ba64b943b7b4a7b985b87575b465b460b4b9a4b1a49574a174b0748754a1937083b073403174ba43b7b4a7548775b487949784a974b374708375ba74ba43b7b4a7a5b48794978474bab4a7))).map Grid.toRows)
private def box10678_9_gram1_run0 : Option (Grid 12) := box10678_9_gram1_run0Rows.map Grid.ofRows
private theorem box10678_9_gram1_run0_eq : (box10678_9_gram0_left.bind (run row10678Orientation.signs 32 0x7096907697b470b460b497849084b674b0545062b041403174ba64b943b7b4a7b985b87575b465b460b4b9a4b1a49574a174b0748754a1937083b073403174ba43b7b4a7548775b487949784a974b374708375ba74ba43b7b4a7a5b48794978474bab4a7)) = box10678_9_gram1_run0 := by decide +kernel

private def box10678_9_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_9_gram1_run0.bind (run row10678Orientation.signs 18 0x7096907697b470b460b497849084b674b0545062b041403174ba64b943b7b4a7b985b875))).map Grid.toRows)
private def box10678_9_gram1_run32 : Option (Grid 12) := box10678_9_gram1_run32Rows.map Grid.ofRows
private theorem box10678_9_gram1_run32_eq : (box10678_9_gram1_run0.bind (run row10678Orientation.signs 18 0x7096907697b470b460b497849084b674b0545062b041403174ba64b943b7b4a7b985b875)) = box10678_9_gram1_run32 := by decide +kernel

private theorem box10678_9_gram1_run : box10678_9_gram0_left.bind (run row10678Orientation.signs 50 0x7096907697b470b460b497849084b674b0545062b041403174ba64b943b7b4a7b985b87575b465b460b4b9a4b1a49574a174b0748754a1937083b073403174ba43b7b4a7548775b487949784a974b374708375ba74ba43b7b4a7a5b48794978474bab4a7) = box10678_9_gram1_run32 :=
  run_from_eq row10678Orientation.signs 32 18 0x7096907697b470b460b497849084b674b0545062b041403174ba64b943b7b4a7b985b87575b465b460b4b9a4b1a49574a174b0748754a1937083b073403174ba43b7b4a7548775b487949784a974b374708375ba74ba43b7b4a7a5b48794978474bab4a7 box10678_9_gram1_run0_eq (box10678_9_gram1_run32_eq)

def box10678_9_gram1 : Tree 12 := .close 50 0x7096907697b470b460b497849084b674b0545062b041403174ba64b943b7b4a7b985b87575b465b460b4b9a4b1a49574a174b0748754a1937083b073403174ba43b7b4a7548775b487949784a974b374708375ba74ba43b7b4a7a5b48794978474bab4a7
private theorem box10678_9_gram1_checked : box10678_9_gram1.checkToFrom row10678Orientation.signs (fun _ => false) box10678_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box10678_9_gram1_run (by decide +kernel)

private def box10678_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_9_gram0_right.bind (run row10678Orientation.signs 6 0x431040314310403143104031))).map Grid.toRows)
private def box10678_9_gram2_run0 : Option (Grid 12) := box10678_9_gram2_run0Rows.map Grid.ofRows
private theorem box10678_9_gram2_run0_eq : (box10678_9_gram0_right.bind (run row10678Orientation.signs 6 0x431040314310403143104031)) = box10678_9_gram2_run0 := by decide +kernel

private theorem box10678_9_gram2_run : box10678_9_gram0_right.bind (run row10678Orientation.signs 6 0x431040314310403143104031) = box10678_9_gram2_run0 :=
  box10678_9_gram2_run0_eq

private def box10678_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_9_gram2_run0 0 0 3 4 (95098254153008) false).map Grid.toRows)
private def box10678_9_gram2_left : Option (Grid 12) := box10678_9_gram2_leftRows.map Grid.ofRows
private theorem box10678_9_gram2_left_eq : splitChild? row10678Orientation.signs box10678_9_gram2_run0 0 0 3 4 (95098254153008) false = box10678_9_gram2_left := by decide +kernel

private def box10678_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_9_gram2_run0 0 0 3 4 (95098254153008) true).map Grid.toRows)
private def box10678_9_gram2_right : Option (Grid 12) := box10678_9_gram2_rightRows.map Grid.ofRows
private theorem box10678_9_gram2_right_eq : splitChild? row10678Orientation.signs box10678_9_gram2_run0 0 0 3 4 (95098254153008) true = box10678_9_gram2_right := by decide +kernel

private def box10678_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_9_gram2_left.bind (run row10678Orientation.signs 14 0x40315340504343914031938453849184908481434391918481434031))).map Grid.toRows)
private def box10678_9_gram3_run0 : Option (Grid 12) := box10678_9_gram3_run0Rows.map Grid.ofRows
private theorem box10678_9_gram3_run0_eq : (box10678_9_gram2_left.bind (run row10678Orientation.signs 14 0x40315340504343914031938453849184908481434391918481434031)) = box10678_9_gram3_run0 := by decide +kernel

private theorem box10678_9_gram3_run : box10678_9_gram2_left.bind (run row10678Orientation.signs 14 0x40315340504343914031938453849184908481434391918481434031) = box10678_9_gram3_run0 :=
  box10678_9_gram3_run0_eq

private def box10678_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_9_gram3_run0 0 0 4 7 (-62565308884138) false).map Grid.toRows)
private def box10678_9_gram3_left : Option (Grid 12) := box10678_9_gram3_leftRows.map Grid.ofRows
private theorem box10678_9_gram3_left_eq : splitChild? row10678Orientation.signs box10678_9_gram3_run0 0 0 4 7 (-62565308884138) false = box10678_9_gram3_left := by decide +kernel

private def box10678_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_9_gram3_run0 0 0 4 7 (-62565308884138) true).map Grid.toRows)
private def box10678_9_gram3_right : Option (Grid 12) := box10678_9_gram3_rightRows.map Grid.ofRows
private theorem box10678_9_gram3_right_eq : splitChild? row10678Orientation.signs box10678_9_gram3_run0 0 0 4 7 (-62565308884138) true = box10678_9_gram3_right := by decide +kernel

private def box10678_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_9_gram3_left.bind (run row10678Orientation.signs 32 0x90629231324042964286869493849231403164b0649843b78694938491849084b074b354b054814380435062403164b05340649843b765b460b48694b354b04364b0b340b074b054b073b0747054b37575b475baa5b4b4a7))).map Grid.toRows)
private def box10678_9_gram4_run0 : Option (Grid 12) := box10678_9_gram4_run0Rows.map Grid.ofRows
private theorem box10678_9_gram4_run0_eq : (box10678_9_gram3_left.bind (run row10678Orientation.signs 32 0x90629231324042964286869493849231403164b0649843b78694938491849084b074b354b054814380435062403164b05340649843b765b460b48694b354b04364b0b340b074b054b073b0747054b37575b475baa5b4b4a7)) = box10678_9_gram4_run0 := by decide +kernel

private def box10678_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_9_gram4_run0.bind (run row10678Orientation.signs 12 0x90629231324042964286869493849231403164b0649843b7))).map Grid.toRows)
private def box10678_9_gram4_run32 : Option (Grid 12) := box10678_9_gram4_run32Rows.map Grid.ofRows
private theorem box10678_9_gram4_run32_eq : (box10678_9_gram4_run0.bind (run row10678Orientation.signs 12 0x90629231324042964286869493849231403164b0649843b7)) = box10678_9_gram4_run32 := by decide +kernel

private theorem box10678_9_gram4_run : box10678_9_gram3_left.bind (run row10678Orientation.signs 44 0x90629231324042964286869493849231403164b0649843b78694938491849084b074b354b054814380435062403164b05340649843b765b460b48694b354b04364b0b340b074b054b073b0747054b37575b475baa5b4b4a7) = box10678_9_gram4_run32 :=
  run_from_eq row10678Orientation.signs 32 12 0x90629231324042964286869493849231403164b0649843b78694938491849084b074b354b054814380435062403164b05340649843b765b460b48694b354b04364b0b340b074b054b073b0747054b37575b475baa5b4b4a7 box10678_9_gram4_run0_eq (box10678_9_gram4_run32_eq)

def box10678_9_gram4 : Tree 12 := .close 44 0x90629231324042964286869493849231403164b0649843b78694938491849084b074b354b054814380435062403164b05340649843b765b460b48694b354b04364b0b340b074b054b073b0747054b37575b475baa5b4b4a7
private theorem box10678_9_gram4_checked : box10678_9_gram4.checkToFrom row10678Orientation.signs (fun _ => false) box10678_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box10678_9_gram4_run (by decide +kernel)

private def box10678_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_9_gram3_right.bind (run row10678Orientation.signs 3 0x907397437043))).map Grid.toRows)
private def box10678_9_gram5_run0 : Option (Grid 12) := box10678_9_gram5_run0Rows.map Grid.ofRows
private theorem box10678_9_gram5_run0_eq : (box10678_9_gram3_right.bind (run row10678Orientation.signs 3 0x907397437043)) = box10678_9_gram5_run0 := by decide +kernel

private theorem box10678_9_gram5_run : box10678_9_gram3_right.bind (run row10678Orientation.signs 3 0x907397437043) = box10678_9_gram5_run0 :=
  box10678_9_gram5_run0_eq

def box10678_9_gram5 : Tree 12 := .close 3 0x907397437043
private theorem box10678_9_gram5_checked : box10678_9_gram5.checkToFrom row10678Orientation.signs (fun _ => false) box10678_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box10678_9_gram5_run (by decide +kernel)

def box10678_9_gram3 : Tree 12 := .split 14 0x40315340504343914031938453849184908481434391918481434031 4 7 (-62565308884138) box10678_9_gram4 box10678_9_gram5
private theorem box10678_9_gram3_checked : box10678_9_gram3.checkToFrom row10678Orientation.signs (fun _ => false) box10678_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box10678_9_gram3_run box10678_9_gram3_left_eq box10678_9_gram3_right_eq box10678_9_gram4_checked box10678_9_gram5_checked

private def box10678_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_9_gram2_right.bind (run row10678Orientation.signs 32 0x43104098809480439062923160b49184b074705481434031743075ba6498a5b7b4a7705486936390a5407430431075baa5b7b0a49384908450847054a04380434031a540431075baa5b75084a04380434031a540431075baa5b75084a04380434031a540431075ba5084a04380434031a54043105084a0438043a04140314310a1838143403143104031))).map Grid.toRows)
private def box10678_9_gram6_run0 : Option (Grid 12) := box10678_9_gram6_run0Rows.map Grid.ofRows
private theorem box10678_9_gram6_run0_eq : (box10678_9_gram2_right.bind (run row10678Orientation.signs 32 0x43104098809480439062923160b49184b074705481434031743075ba6498a5b7b4a7705486936390a5407430431075baa5b7b0a49384908450847054a04380434031a540431075baa5b75084a04380434031a540431075baa5b75084a04380434031a540431075ba5084a04380434031a54043105084a0438043a04140314310a1838143403143104031)) = box10678_9_gram6_run0 := by decide +kernel

private def box10678_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_9_gram6_run0.bind (run row10678Orientation.signs 32 0x43104098809480439062923160b49184b074705481434031743075ba6498a5b7b4a7705486936390a5407430431075baa5b7b0a49384908450847054a04380434031a540431075baa5b7))).map Grid.toRows)
private def box10678_9_gram6_run32 : Option (Grid 12) := box10678_9_gram6_run32Rows.map Grid.ofRows
private theorem box10678_9_gram6_run32_eq : (box10678_9_gram6_run0.bind (run row10678Orientation.signs 32 0x43104098809480439062923160b49184b074705481434031743075ba6498a5b7b4a7705486936390a5407430431075baa5b7b0a49384908450847054a04380434031a540431075baa5b7)) = box10678_9_gram6_run32 := by decide +kernel

private def box10678_9_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_9_gram6_run32.bind (run row10678Orientation.signs 5 0x43104098809480439062))).map Grid.toRows)
private def box10678_9_gram6_run64 : Option (Grid 12) := box10678_9_gram6_run64Rows.map Grid.ofRows
private theorem box10678_9_gram6_run64_eq : (box10678_9_gram6_run32.bind (run row10678Orientation.signs 5 0x43104098809480439062)) = box10678_9_gram6_run64 := by decide +kernel

private theorem box10678_9_gram6_run : box10678_9_gram2_right.bind (run row10678Orientation.signs 69 0x43104098809480439062923160b49184b074705481434031743075ba6498a5b7b4a7705486936390a5407430431075baa5b7b0a49384908450847054a04380434031a540431075baa5b75084a04380434031a540431075baa5b75084a04380434031a540431075ba5084a04380434031a54043105084a0438043a04140314310a1838143403143104031) = box10678_9_gram6_run64 :=
  run_from_eq row10678Orientation.signs 32 37 0x43104098809480439062923160b49184b074705481434031743075ba6498a5b7b4a7705486936390a5407430431075baa5b7b0a49384908450847054a04380434031a540431075baa5b75084a04380434031a540431075baa5b75084a04380434031a540431075ba5084a04380434031a54043105084a0438043a04140314310a1838143403143104031 box10678_9_gram6_run0_eq (run_from_eq row10678Orientation.signs 32 5 0x43104098809480439062923160b49184b074705481434031743075ba6498a5b7b4a7705486936390a5407430431075baa5b7b0a49384908450847054a04380434031a540431075baa5b7 box10678_9_gram6_run32_eq (box10678_9_gram6_run64_eq))

def box10678_9_gram6 : Tree 12 := .close 69 0x43104098809480439062923160b49184b074705481434031743075ba6498a5b7b4a7705486936390a5407430431075baa5b7b0a49384908450847054a04380434031a540431075baa5b75084a04380434031a540431075baa5b75084a04380434031a540431075ba5084a04380434031a54043105084a0438043a04140314310a1838143403143104031
private theorem box10678_9_gram6_checked : box10678_9_gram6.checkToFrom row10678Orientation.signs (fun _ => false) box10678_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box10678_9_gram6_run (by decide +kernel)

def box10678_9_gram2 : Tree 12 := .split 6 0x431040314310403143104031 3 4 (95098254153008) box10678_9_gram3 box10678_9_gram6
private theorem box10678_9_gram2_checked : box10678_9_gram2.checkToFrom row10678Orientation.signs (fun _ => false) box10678_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box10678_9_gram2_run box10678_9_gram2_left_eq box10678_9_gram2_right_eq box10678_9_gram3_checked box10678_9_gram6_checked

def box10678_9_gram0 : Tree 12 := .split 12 0x321021303210213032102130321074ba9083439121303210 4 7 (-100724898904025) box10678_9_gram1 box10678_9_gram2
private theorem box10678_9_gram0_checked : box10678_9_gram0.checkToFrom row10678Orientation.signs (fun _ => false) box10678_9_start = true :=
  Tree.checkToFrom_split_eq box10678_9_gram0_run box10678_9_gram0_left_eq box10678_9_gram0_right_eq box10678_9_gram1_checked box10678_9_gram2_checked

def box10678_9 : CoherenceTree 12 := .box box10678_9_gram0

theorem box10678_9_checked : box10678_9.withAngles row10678Pattern row10678Orientation.signs row10678Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10678Pattern) (s := row10678Orientation.signs) (cuts := row10678Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box10678_9_gram0)
    box10678_9_start_eq box10678_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
