module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30492Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30492Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30492 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30492_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30492Pattern row30492Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box30492_0_start : Option (Grid 12) := box30492_0_startRows.map Grid.ofRows
private theorem box30492_0_start_eq : (some (angleStart row30492Pattern row30492Cuts (203787883138514, 204526754952379))) = box30492_0_start := by decide +kernel

private def box30492_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_0_start.bind (run row30492Orientation.signs 6 0xb184b982b07240313160b297))).map Grid.toRows)
private def box30492_0_gram0_run0 : Option (Grid 12) := box30492_0_gram0_run0Rows.map Grid.ofRows
private theorem box30492_0_gram0_run0_eq : (box30492_0_start.bind (run row30492Orientation.signs 6 0xb184b982b07240313160b297)) = box30492_0_gram0_run0 := by decide +kernel

private theorem box30492_0_gram0_run : box30492_0_start.bind (run row30492Orientation.signs 6 0xb184b982b07240313160b297) = box30492_0_gram0_run0 :=
  box30492_0_gram0_run0_eq

private def box30492_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30492Orientation.signs box30492_0_gram0_run0 0 0 6 8 (-121865349247444) false).map Grid.toRows)
private def box30492_0_gram0_left : Option (Grid 12) := box30492_0_gram0_leftRows.map Grid.ofRows
private theorem box30492_0_gram0_left_eq : splitChild? row30492Orientation.signs box30492_0_gram0_run0 0 0 6 8 (-121865349247444) false = box30492_0_gram0_left := by decide +kernel

private def box30492_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30492Orientation.signs box30492_0_gram0_run0 0 0 6 8 (-121865349247444) true).map Grid.toRows)
private def box30492_0_gram0_right : Option (Grid 12) := box30492_0_gram0_rightRows.map Grid.ofRows
private theorem box30492_0_gram0_right_eq : splitChild? row30492Orientation.signs box30492_0_gram0_run0 0 0 6 8 (-121865349247444) true = box30492_0_gram0_right := by decide +kernel

private def box30492_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_0_gram0_left.bind (run row30492Orientation.signs 3 0xb5a864a8a865))).map Grid.toRows)
private def box30492_0_gram1_run0 : Option (Grid 12) := box30492_0_gram1_run0Rows.map Grid.ofRows
private theorem box30492_0_gram1_run0_eq : (box30492_0_gram0_left.bind (run row30492Orientation.signs 3 0xb5a864a8a865)) = box30492_0_gram1_run0 := by decide +kernel

private theorem box30492_0_gram1_run : box30492_0_gram0_left.bind (run row30492Orientation.signs 3 0xb5a864a8a865) = box30492_0_gram1_run0 :=
  box30492_0_gram1_run0_eq

private def box30492_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30492Orientation.signs box30492_0_gram1_run0 0 0 6 8 (-163196052099912) false).map Grid.toRows)
private def box30492_0_gram1_left : Option (Grid 12) := box30492_0_gram1_leftRows.map Grid.ofRows
private theorem box30492_0_gram1_left_eq : splitChild? row30492Orientation.signs box30492_0_gram1_run0 0 0 6 8 (-163196052099912) false = box30492_0_gram1_left := by decide +kernel

private def box30492_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30492Orientation.signs box30492_0_gram1_run0 0 0 6 8 (-163196052099912) true).map Grid.toRows)
private def box30492_0_gram1_right : Option (Grid 12) := box30492_0_gram1_rightRows.map Grid.ofRows
private theorem box30492_0_gram1_right_eq : splitChild? row30492Orientation.signs box30492_0_gram1_run0 0 0 6 8 (-163196052099912) true = box30492_0_gram1_right := by decide +kernel

private def box30492_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_0_gram1_left.bind (run row30492Orientation.signs 32 0x5032504140a85398329832b7549792b6a8969586b38682b58695b685b2858265a0848093a0635063a953975386b295b274b290b260b27592b492b982b372b072a072b5627032b06174bab5a8b4a85398329832b7b29792b6a896b685b285a975a375b163b063a753615395b2b492b982a082b562428095b8b5a842a8a3b7b297a2b692b642a69586b386a386a286a7b5b685a8658265b562b680))).map Grid.toRows)
private def box30492_0_gram2_run0 : Option (Grid 12) := box30492_0_gram2_run0Rows.map Grid.ofRows
private theorem box30492_0_gram2_run0_eq : (box30492_0_gram1_left.bind (run row30492Orientation.signs 32 0x5032504140a85398329832b7549792b6a8969586b38682b58695b685b2858265a0848093a0635063a953975386b295b274b290b260b27592b492b982b372b072a072b5627032b06174bab5a8b4a85398329832b7b29792b6a896b685b285a975a375b163b063a753615395b2b492b982a082b562428095b8b5a842a8a3b7b297a2b692b642a69586b386a386a286a7b5b685a8658265b562b680)) = box30492_0_gram2_run0 := by decide +kernel

private def box30492_0_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_0_gram2_run0.bind (run row30492Orientation.signs 32 0x5032504140a85398329832b7549792b6a8969586b38682b58695b685b2858265a0848093a0635063a953975386b295b274b290b260b27592b492b982b372b072a072b5627032b06174bab5a8b4a85398329832b7b29792b6a896))).map Grid.toRows)
private def box30492_0_gram2_run32 : Option (Grid 12) := box30492_0_gram2_run32Rows.map Grid.ofRows
private theorem box30492_0_gram2_run32_eq : (box30492_0_gram2_run0.bind (run row30492Orientation.signs 32 0x5032504140a85398329832b7549792b6a8969586b38682b58695b685b2858265a0848093a0635063a953975386b295b274b290b260b27592b492b982b372b072a072b5627032b06174bab5a8b4a85398329832b7b29792b6a896)) = box30492_0_gram2_run32 := by decide +kernel

private def box30492_0_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_0_gram2_run32.bind (run row30492Orientation.signs 13 0x5032504140a85398329832b7549792b6a8969586b38682b58695))).map Grid.toRows)
private def box30492_0_gram2_run64 : Option (Grid 12) := box30492_0_gram2_run64Rows.map Grid.ofRows
private theorem box30492_0_gram2_run64_eq : (box30492_0_gram2_run32.bind (run row30492Orientation.signs 13 0x5032504140a85398329832b7549792b6a8969586b38682b58695)) = box30492_0_gram2_run64 := by decide +kernel

private theorem box30492_0_gram2_run : box30492_0_gram1_left.bind (run row30492Orientation.signs 77 0x5032504140a85398329832b7549792b6a8969586b38682b58695b685b2858265a0848093a0635063a953975386b295b274b290b260b27592b492b982b372b072a072b5627032b06174bab5a8b4a85398329832b7b29792b6a896b685b285a975a375b163b063a753615395b2b492b982a082b562428095b8b5a842a8a3b7b297a2b692b642a69586b386a386a286a7b5b685a8658265b562b680) = box30492_0_gram2_run64 :=
  run_from_eq row30492Orientation.signs 32 45 0x5032504140a85398329832b7549792b6a8969586b38682b58695b685b2858265a0848093a0635063a953975386b295b274b290b260b27592b492b982b372b072a072b5627032b06174bab5a8b4a85398329832b7b29792b6a896b685b285a975a375b163b063a753615395b2b492b982a082b562428095b8b5a842a8a3b7b297a2b692b642a69586b386a386a286a7b5b685a8658265b562b680 box30492_0_gram2_run0_eq (run_from_eq row30492Orientation.signs 32 13 0x5032504140a85398329832b7549792b6a8969586b38682b58695b685b2858265a0848093a0635063a953975386b295b274b290b260b27592b492b982b372b072a072b5627032b06174bab5a8b4a85398329832b7b29792b6a896 box30492_0_gram2_run32_eq (box30492_0_gram2_run64_eq))

def box30492_0_gram2 : Tree 12 := .close 77 0x5032504140a85398329832b7549792b6a8969586b38682b58695b685b2858265a0848093a0635063a953975386b295b274b290b260b27592b492b982b372b072a072b5627032b06174bab5a8b4a85398329832b7b29792b6a896b685b285a975a375b163b063a753615395b2b492b982a082b562428095b8b5a842a8a3b7b297a2b692b642a69586b386a386a286a7b5b685a8658265b562b680
private theorem box30492_0_gram2_checked : box30492_0_gram2.checkToFrom row30492Orientation.signs (fun _ => false) box30492_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box30492_0_gram2_run (by decide +kernel)

private def box30492_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_0_gram1_right.bind (run row30492Orientation.signs 32 0x321021b8b297b19731a681966185a37591a4a154815461a38193a563a163a75371536153756254a16391a361a93197317631312071b921b9a37591a4a154a983a563a1637153615371b9a9b7a3759163a753a361b1603160a3b7b2976153a7b2b982b68254a8b3985398b297a386b163b982b6829582b382b08231602130639832989586a2868265a1545481))).map Grid.toRows)
private def box30492_0_gram3_run0 : Option (Grid 12) := box30492_0_gram3_run0Rows.map Grid.ofRows
private theorem box30492_0_gram3_run0_eq : (box30492_0_gram1_right.bind (run row30492Orientation.signs 32 0x321021b8b297b19731a681966185a37591a4a154815461a38193a563a163a75371536153756254a16391a361a93197317631312071b921b9a37591a4a154a983a563a1637153615371b9a9b7a3759163a753a361b1603160a3b7b2976153a7b2b982b68254a8b3985398b297a386b163b982b6829582b382b08231602130639832989586a2868265a1545481)) = box30492_0_gram3_run0 := by decide +kernel

private def box30492_0_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_0_gram3_run0.bind (run row30492Orientation.signs 32 0x321021b8b297b19731a681966185a37591a4a154815461a38193a563a163a75371536153756254a16391a361a93197317631312071b921b9a37591a4a154a983a563a1637153615371b9a9b7))).map Grid.toRows)
private def box30492_0_gram3_run32 : Option (Grid 12) := box30492_0_gram3_run32Rows.map Grid.ofRows
private theorem box30492_0_gram3_run32_eq : (box30492_0_gram3_run0.bind (run row30492Orientation.signs 32 0x321021b8b297b19731a681966185a37591a4a154815461a38193a563a163a75371536153756254a16391a361a93197317631312071b921b9a37591a4a154a983a563a1637153615371b9a9b7)) = box30492_0_gram3_run32 := by decide +kernel

private def box30492_0_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_0_gram3_run32.bind (run row30492Orientation.signs 6 0x321021b8b297b19731a68196))).map Grid.toRows)
private def box30492_0_gram3_run64 : Option (Grid 12) := box30492_0_gram3_run64Rows.map Grid.ofRows
private theorem box30492_0_gram3_run64_eq : (box30492_0_gram3_run32.bind (run row30492Orientation.signs 6 0x321021b8b297b19731a68196)) = box30492_0_gram3_run64 := by decide +kernel

private theorem box30492_0_gram3_run : box30492_0_gram1_right.bind (run row30492Orientation.signs 70 0x321021b8b297b19731a681966185a37591a4a154815461a38193a563a163a75371536153756254a16391a361a93197317631312071b921b9a37591a4a154a983a563a1637153615371b9a9b7a3759163a753a361b1603160a3b7b2976153a7b2b982b68254a8b3985398b297a386b163b982b6829582b382b08231602130639832989586a2868265a1545481) = box30492_0_gram3_run64 :=
  run_from_eq row30492Orientation.signs 32 38 0x321021b8b297b19731a681966185a37591a4a154815461a38193a563a163a75371536153756254a16391a361a93197317631312071b921b9a37591a4a154a983a563a1637153615371b9a9b7a3759163a753a361b1603160a3b7b2976153a7b2b982b68254a8b3985398b297a386b163b982b6829582b382b08231602130639832989586a2868265a1545481 box30492_0_gram3_run0_eq (run_from_eq row30492Orientation.signs 32 6 0x321021b8b297b19731a681966185a37591a4a154815461a38193a563a163a75371536153756254a16391a361a93197317631312071b921b9a37591a4a154a983a563a1637153615371b9a9b7 box30492_0_gram3_run32_eq (box30492_0_gram3_run64_eq))

def box30492_0_gram3 : Tree 12 := .close 70 0x321021b8b297b19731a681966185a37591a4a154815461a38193a563a163a75371536153756254a16391a361a93197317631312071b921b9a37591a4a154a983a563a1637153615371b9a9b7a3759163a753a361b1603160a3b7b2976153a7b2b982b68254a8b3985398b297a386b163b982b6829582b382b08231602130639832989586a2868265a1545481
private theorem box30492_0_gram3_checked : box30492_0_gram3.checkToFrom row30492Orientation.signs (fun _ => false) box30492_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box30492_0_gram3_run (by decide +kernel)

def box30492_0_gram1 : Tree 12 := .split 3 0xb5a864a8a865 6 8 (-163196052099912) box30492_0_gram2 box30492_0_gram3
private theorem box30492_0_gram1_checked : box30492_0_gram1.checkToFrom row30492Orientation.signs (fun _ => false) box30492_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box30492_0_gram1_run box30492_0_gram1_left_eq box30492_0_gram1_right_eq box30492_0_gram2_checked box30492_0_gram3_checked

private def box30492_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_0_gram0_right.bind (run row30492Orientation.signs 7 0x4286648042804210218640866485))).map Grid.toRows)
private def box30492_0_gram4_run0 : Option (Grid 12) := box30492_0_gram4_run0Rows.map Grid.ofRows
private theorem box30492_0_gram4_run0_eq : (box30492_0_gram0_right.bind (run row30492Orientation.signs 7 0x4286648042804210218640866485)) = box30492_0_gram4_run0 := by decide +kernel

private theorem box30492_0_gram4_run : box30492_0_gram0_right.bind (run row30492Orientation.signs 7 0x4286648042804210218640866485) = box30492_0_gram4_run0 :=
  box30492_0_gram4_run0_eq

private def box30492_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30492Orientation.signs box30492_0_gram4_run0 0 0 6 8 (-82870090571066) false).map Grid.toRows)
private def box30492_0_gram4_left : Option (Grid 12) := box30492_0_gram4_leftRows.map Grid.ofRows
private theorem box30492_0_gram4_left_eq : splitChild? row30492Orientation.signs box30492_0_gram4_run0 0 0 6 8 (-82870090571066) false = box30492_0_gram4_left := by decide +kernel

private def box30492_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30492Orientation.signs box30492_0_gram4_run0 0 0 6 8 (-82870090571066) true).map Grid.toRows)
private def box30492_0_gram4_right : Option (Grid 12) := box30492_0_gram4_rightRows.map Grid.ofRows
private theorem box30492_0_gram4_right_eq : splitChild? row30492Orientation.signs box30492_0_gram4_run0 0 0 6 8 (-82870090571066) true = box30492_0_gram4_right := by decide +kernel

private def box30492_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_0_gram4_left.bind (run row30492Orientation.signs 32 0x106461536082864240614280316084ba64ba5398b4a64286b6a495a4a9646153b682b48264826082845142808160316064bab2975496806361538492b982b682b482648260824082428031606398539895864286826580636082))).map Grid.toRows)
private def box30492_0_gram5_run0 : Option (Grid 12) := box30492_0_gram5_run0Rows.map Grid.ofRows
private theorem box30492_0_gram5_run0_eq : (box30492_0_gram4_left.bind (run row30492Orientation.signs 32 0x106461536082864240614280316084ba64ba5398b4a64286b6a495a4a9646153b682b48264826082845142808160316064bab2975496806361538492b982b682b482648260824082428031606398539895864286826580636082)) = box30492_0_gram5_run0 := by decide +kernel

private def box30492_0_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_0_gram5_run0.bind (run row30492Orientation.signs 13 0x106461536082864240614280316084ba64ba5398b4a64286b6a4))).map Grid.toRows)
private def box30492_0_gram5_run32 : Option (Grid 12) := box30492_0_gram5_run32Rows.map Grid.ofRows
private theorem box30492_0_gram5_run32_eq : (box30492_0_gram5_run0.bind (run row30492Orientation.signs 13 0x106461536082864240614280316084ba64ba5398b4a64286b6a4)) = box30492_0_gram5_run32 := by decide +kernel

private theorem box30492_0_gram5_run : box30492_0_gram4_left.bind (run row30492Orientation.signs 45 0x106461536082864240614280316084ba64ba5398b4a64286b6a495a4a9646153b682b48264826082845142808160316064bab2975496806361538492b982b682b482648260824082428031606398539895864286826580636082) = box30492_0_gram5_run32 :=
  run_from_eq row30492Orientation.signs 32 13 0x106461536082864240614280316084ba64ba5398b4a64286b6a495a4a9646153b682b48264826082845142808160316064bab2975496806361538492b982b682b482648260824082428031606398539895864286826580636082 box30492_0_gram5_run0_eq (box30492_0_gram5_run32_eq)

def box30492_0_gram5 : Tree 12 := .close 45 0x106461536082864240614280316084ba64ba5398b4a64286b6a495a4a9646153b682b48264826082845142808160316064bab2975496806361538492b982b682b482648260824082428031606398539895864286826580636082
private theorem box30492_0_gram5_checked : box30492_0_gram5.checkToFrom row30492Orientation.signs (fun _ => false) box30492_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box30492_0_gram5_run (by decide +kernel)

private def box30492_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_0_gram4_right.bind (run row30492Orientation.signs 9 0x842042866485826586548063648286918160))).map Grid.toRows)
private def box30492_0_gram6_run0 : Option (Grid 12) := box30492_0_gram6_run0Rows.map Grid.ofRows
private theorem box30492_0_gram6_run0_eq : (box30492_0_gram4_right.bind (run row30492Orientation.signs 9 0x842042866485826586548063648286918160)) = box30492_0_gram6_run0 := by decide +kernel

private theorem box30492_0_gram6_run : box30492_0_gram4_right.bind (run row30492Orientation.signs 9 0x842042866485826586548063648286918160) = box30492_0_gram6_run0 :=
  box30492_0_gram6_run0_eq

def box30492_0_gram6 : Tree 12 := .close 9 0x842042866485826586548063648286918160
private theorem box30492_0_gram6_checked : box30492_0_gram6.checkToFrom row30492Orientation.signs (fun _ => false) box30492_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box30492_0_gram6_run (by decide +kernel)

def box30492_0_gram4 : Tree 12 := .split 7 0x4286648042804210218640866485 6 8 (-82870090571066) box30492_0_gram5 box30492_0_gram6
private theorem box30492_0_gram4_checked : box30492_0_gram4.checkToFrom row30492Orientation.signs (fun _ => false) box30492_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box30492_0_gram4_run box30492_0_gram4_left_eq box30492_0_gram4_right_eq box30492_0_gram5_checked box30492_0_gram6_checked

def box30492_0_gram0 : Tree 12 := .split 6 0xb184b982b07240313160b297 6 8 (-121865349247444) box30492_0_gram1 box30492_0_gram4
private theorem box30492_0_gram0_checked : box30492_0_gram0.checkToFrom row30492Orientation.signs (fun _ => false) box30492_0_start = true :=
  Tree.checkToFrom_split_eq box30492_0_gram0_run box30492_0_gram0_left_eq box30492_0_gram0_right_eq box30492_0_gram1_checked box30492_0_gram4_checked

def box30492_0 : CoherenceTree 12 := .box box30492_0_gram0

theorem box30492_0_checked : box30492_0.withAngles row30492Pattern row30492Orientation.signs row30492Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30492Pattern) (s := row30492Orientation.signs) (cuts := row30492Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box30492_0_gram0)
    box30492_0_start_eq box30492_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
