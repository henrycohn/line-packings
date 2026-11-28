module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram459_left.bind (run row27686Orientation.signs 5 0x43a7817387a175a1a471))).map Grid.toRows)
private def box27686_25_gram460_run0 : Option (Grid 12) := box27686_25_gram460_run0Rows.map Grid.ofRows
private theorem box27686_25_gram460_run0_eq : (box27686_25_gram459_left.bind (run row27686Orientation.signs 5 0x43a7817387a175a1a471)) = box27686_25_gram460_run0 := by decide +kernel

private theorem box27686_25_gram460_run : box27686_25_gram459_left.bind (run row27686Orientation.signs 5 0x43a7817387a175a1a471) = box27686_25_gram460_run0 :=
  box27686_25_gram460_run0_eq

private def box27686_25_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram460_run0 0 0 3 7 (7877775931097) false).map Grid.toRows)
private def box27686_25_gram460_left : Option (Grid 12) := box27686_25_gram460_leftRows.map Grid.ofRows
private theorem box27686_25_gram460_left_eq : splitChild? row27686Orientation.signs box27686_25_gram460_run0 0 0 3 7 (7877775931097) false = box27686_25_gram460_left := by decide +kernel

private def box27686_25_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram460_run0 0 0 3 7 (7877775931097) true).map Grid.toRows)
private def box27686_25_gram460_right : Option (Grid 12) := box27686_25_gram460_rightRows.map Grid.ofRows
private theorem box27686_25_gram460_right_eq : splitChild? row27686Orientation.signs box27686_25_gram460_run0 0 0 3 7 (7877775931097) true = box27686_25_gram460_right := by decide +kernel

private def box27686_25_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram460_left.bind (run row27686Orientation.signs 32 0x82735273917381732173615287a1213032109174978352738173217387a19731213098103210917497838173217387a1213032109840213032108473817321738073703287a1847143712130321043a7817321735371))).map Grid.toRows)
private def box27686_25_gram461_run0 : Option (Grid 12) := box27686_25_gram461_run0Rows.map Grid.ofRows
private theorem box27686_25_gram461_run0_eq : (box27686_25_gram460_left.bind (run row27686Orientation.signs 32 0x82735273917381732173615287a1213032109174978352738173217387a19731213098103210917497838173217387a1213032109840213032108473817321738073703287a1847143712130321043a7817321735371)) = box27686_25_gram461_run0 := by decide +kernel

private def box27686_25_gram461_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram461_run0.bind (run row27686Orientation.signs 11 0x82735273917381732173615287a12130321091749783))).map Grid.toRows)
private def box27686_25_gram461_run32 : Option (Grid 12) := box27686_25_gram461_run32Rows.map Grid.ofRows
private theorem box27686_25_gram461_run32_eq : (box27686_25_gram461_run0.bind (run row27686Orientation.signs 11 0x82735273917381732173615287a12130321091749783)) = box27686_25_gram461_run32 := by decide +kernel

private theorem box27686_25_gram461_run : box27686_25_gram460_left.bind (run row27686Orientation.signs 43 0x82735273917381732173615287a1213032109174978352738173217387a19731213098103210917497838173217387a1213032109840213032108473817321738073703287a1847143712130321043a7817321735371) = box27686_25_gram461_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x82735273917381732173615287a1213032109174978352738173217387a19731213098103210917497838173217387a1213032109840213032108473817321738073703287a1847143712130321043a7817321735371 box27686_25_gram461_run0_eq (box27686_25_gram461_run32_eq)

private def box27686_25_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram461_run32 0 0 1 7 (-61157902896872) false).map Grid.toRows)
private def box27686_25_gram461_left : Option (Grid 12) := box27686_25_gram461_leftRows.map Grid.ofRows
private theorem box27686_25_gram461_left_eq : splitChild? row27686Orientation.signs box27686_25_gram461_run32 0 0 1 7 (-61157902896872) false = box27686_25_gram461_left := by decide +kernel

private def box27686_25_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram461_run32 0 0 1 7 (-61157902896872) true).map Grid.toRows)
private def box27686_25_gram461_right : Option (Grid 12) := box27686_25_gram461_rightRows.map Grid.ofRows
private theorem box27686_25_gram461_right_eq : splitChild? row27686Orientation.signs box27686_25_gram461_run32 0 0 1 7 (-61157902896872) true = box27686_25_gram461_right := by decide +kernel

private def box27686_25_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram461_left.bind (run row27686Orientation.signs 32 0x98b696a5987386739573a65396726352763287a1a9819281a9719571537197319810321063b996b8b39895749274917497839873827352739173817380737653637287a175a1a37153719741862121303210))).map Grid.toRows)
private def box27686_25_gram462_run0 : Option (Grid 12) := box27686_25_gram462_run0Rows.map Grid.ofRows
private theorem box27686_25_gram462_run0_eq : (box27686_25_gram461_left.bind (run row27686Orientation.signs 32 0x98b696a5987386739573a65396726352763287a1a9819281a9719571537197319810321063b996b8b39895749274917497839873827352739173817380737653637287a175a1a37153719741862121303210)) = box27686_25_gram462_run0 := by decide +kernel

private def box27686_25_gram462_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram462_run0.bind (run row27686Orientation.signs 9 0x98b696a5987386739573a653967263527632))).map Grid.toRows)
private def box27686_25_gram462_run32 : Option (Grid 12) := box27686_25_gram462_run32Rows.map Grid.ofRows
private theorem box27686_25_gram462_run32_eq : (box27686_25_gram462_run0.bind (run row27686Orientation.signs 9 0x98b696a5987386739573a653967263527632)) = box27686_25_gram462_run32 := by decide +kernel

private theorem box27686_25_gram462_run : box27686_25_gram461_left.bind (run row27686Orientation.signs 41 0x98b696a5987386739573a65396726352763287a1a9819281a9719571537197319810321063b996b8b39895749274917497839873827352739173817380737653637287a175a1a37153719741862121303210) = box27686_25_gram462_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x98b696a5987386739573a65396726352763287a1a9819281a9719571537197319810321063b996b8b39895749274917497839873827352739173817380737653637287a175a1a37153719741862121303210 box27686_25_gram462_run0_eq (box27686_25_gram462_run32_eq)

def box27686_25_gram462 : Tree 12 := .close 41 0x98b696a5987386739573a65396726352763287a1a9819281a9719571537197319810321063b996b8b39895749274917497839873827352739173817380737653637287a175a1a37153719741862121303210
private theorem box27686_25_gram462_checked : box27686_25_gram462.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram461_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram462_run (by decide +kernel)

private def box27686_25_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram461_right.bind (run row27686Orientation.signs 32 0x409898b6807387a180919671847197318621762198402130321096b891749783827381732173807376536152703287a18471903140318621984021306320321084938273527381732173615287a175a180918471537143713210))).map Grid.toRows)
private def box27686_25_gram463_run0 : Option (Grid 12) := box27686_25_gram463_run0Rows.map Grid.ofRows
private theorem box27686_25_gram463_run0_eq : (box27686_25_gram461_right.bind (run row27686Orientation.signs 32 0x409898b6807387a180919671847197318621762198402130321096b891749783827381732173807376536152703287a18471903140318621984021306320321084938273527381732173615287a175a180918471537143713210)) = box27686_25_gram463_run0 := by decide +kernel

private def box27686_25_gram463_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram463_run0.bind (run row27686Orientation.signs 13 0x409898b6807387a1809196718471973186217621984021303210))).map Grid.toRows)
private def box27686_25_gram463_run32 : Option (Grid 12) := box27686_25_gram463_run32Rows.map Grid.ofRows
private theorem box27686_25_gram463_run32_eq : (box27686_25_gram463_run0.bind (run row27686Orientation.signs 13 0x409898b6807387a1809196718471973186217621984021303210)) = box27686_25_gram463_run32 := by decide +kernel

private theorem box27686_25_gram463_run : box27686_25_gram461_right.bind (run row27686Orientation.signs 45 0x409898b6807387a180919671847197318621762198402130321096b891749783827381732173807376536152703287a18471903140318621984021306320321084938273527381732173615287a175a180918471537143713210) = box27686_25_gram463_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x409898b6807387a180919671847197318621762198402130321096b891749783827381732173807376536152703287a18471903140318621984021306320321084938273527381732173615287a175a180918471537143713210 box27686_25_gram463_run0_eq (box27686_25_gram463_run32_eq)

def box27686_25_gram463 : Tree 12 := .close 45 0x409898b6807387a180919671847197318621762198402130321096b891749783827381732173807376536152703287a18471903140318621984021306320321084938273527381732173615287a175a180918471537143713210
private theorem box27686_25_gram463_checked : box27686_25_gram463.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram461_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram463_run (by decide +kernel)

def box27686_25_gram461 : Tree 12 := .split 43 0x82735273917381732173615287a1213032109174978352738173217387a19731213098103210917497838173217387a1213032109840213032108473817321738073703287a1847143712130321043a7817321735371 1 7 (-61157902896872) box27686_25_gram462 box27686_25_gram463
private theorem box27686_25_gram461_checked : box27686_25_gram461.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram460_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram461_run box27686_25_gram461_left_eq box27686_25_gram461_right_eq box27686_25_gram462_checked box27686_25_gram463_checked

private def box27686_25_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram460_right.bind (run row27686Orientation.signs 32 0x2173807387a1809184719031849021303210b398b7949174978391738173217387a1213098103210917497838173217387a181738073703287a198408471403184738173807387a143717031))).map Grid.toRows)
private def box27686_25_gram464_run0 : Option (Grid 12) := box27686_25_gram464_run0Rows.map Grid.ofRows
private theorem box27686_25_gram464_run0_eq : (box27686_25_gram460_right.bind (run row27686Orientation.signs 32 0x2173807387a1809184719031849021303210b398b7949174978391738173217387a1213098103210917497838173217387a181738073703287a198408471403184738173807387a143717031)) = box27686_25_gram464_run0 := by decide +kernel

private def box27686_25_gram464_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram464_run0.bind (run row27686Orientation.signs 6 0x2173807387a1809184719031))).map Grid.toRows)
private def box27686_25_gram464_run32 : Option (Grid 12) := box27686_25_gram464_run32Rows.map Grid.ofRows
private theorem box27686_25_gram464_run32_eq : (box27686_25_gram464_run0.bind (run row27686Orientation.signs 6 0x2173807387a1809184719031)) = box27686_25_gram464_run32 := by decide +kernel

private theorem box27686_25_gram464_run : box27686_25_gram460_right.bind (run row27686Orientation.signs 38 0x2173807387a1809184719031849021303210b398b7949174978391738173217387a1213098103210917497838173217387a181738073703287a198408471403184738173807387a143717031) = box27686_25_gram464_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x2173807387a1809184719031849021303210b398b7949174978391738173217387a1213098103210917497838173217387a181738073703287a198408471403184738173807387a143717031 box27686_25_gram464_run0_eq (box27686_25_gram464_run32_eq)

private def box27686_25_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram464_run32 0 0 1 7 (-61157902896872) false).map Grid.toRows)
private def box27686_25_gram464_left : Option (Grid 12) := box27686_25_gram464_leftRows.map Grid.ofRows
private theorem box27686_25_gram464_left_eq : splitChild? row27686Orientation.signs box27686_25_gram464_run32 0 0 1 7 (-61157902896872) false = box27686_25_gram464_left := by decide +kernel

private def box27686_25_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram464_run32 0 0 1 7 (-61157902896872) true).map Grid.toRows)
private def box27686_25_gram464_right : Option (Grid 12) := box27686_25_gram464_rightRows.map Grid.ofRows
private theorem box27686_25_gram464_right_eq : splitChild? row27686Orientation.signs box27686_25_gram464_run32 0 0 1 7 (-61157902896872) true = box27686_25_gram464_right := by decide +kernel

private def box27686_25_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram464_left.bind (run row27686Orientation.signs 32 0x753275a1537132a0a190a980a380a270a098a08752b67194b28491749783a08370839873b573b273a2738273807387a187918091b781b481a9718471a3715371874197314231903170313210b398b19891748493b193978398739173817387a175a143719741))).map Grid.toRows)
private def box27686_25_gram465_run0 : Option (Grid 12) := box27686_25_gram465_run0Rows.map Grid.ofRows
private theorem box27686_25_gram465_run0_eq : (box27686_25_gram464_left.bind (run row27686Orientation.signs 32 0x753275a1537132a0a190a980a380a270a098a08752b67194b28491749783a08370839873b573b273a2738273807387a187918091b781b481a9718471a3715371874197314231903170313210b398b19891748493b193978398739173817387a175a143719741)) = box27686_25_gram465_run0 := by decide +kernel

private def box27686_25_gram465_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram465_run0.bind (run row27686Orientation.signs 19 0x753275a1537132a0a190a980a380a270a098a08752b67194b28491749783a08370839873b573))).map Grid.toRows)
private def box27686_25_gram465_run32 : Option (Grid 12) := box27686_25_gram465_run32Rows.map Grid.ofRows
private theorem box27686_25_gram465_run32_eq : (box27686_25_gram465_run0.bind (run row27686Orientation.signs 19 0x753275a1537132a0a190a980a380a270a098a08752b67194b28491749783a08370839873b573)) = box27686_25_gram465_run32 := by decide +kernel

private theorem box27686_25_gram465_run : box27686_25_gram464_left.bind (run row27686Orientation.signs 51 0x753275a1537132a0a190a980a380a270a098a08752b67194b28491749783a08370839873b573b273a2738273807387a187918091b781b481a9718471a3715371874197314231903170313210b398b19891748493b193978398739173817387a175a143719741) = box27686_25_gram465_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x753275a1537132a0a190a980a380a270a098a08752b67194b28491749783a08370839873b573b273a2738273807387a187918091b781b481a9718471a3715371874197314231903170313210b398b19891748493b193978398739173817387a175a143719741 box27686_25_gram465_run0_eq (box27686_25_gram465_run32_eq)

def box27686_25_gram465 : Tree 12 := .close 51 0x753275a1537132a0a190a980a380a270a098a08752b67194b28491749783a08370839873b573b273a2738273807387a187918091b781b481a9718471a3715371874197314231903170313210b398b19891748493b193978398739173817387a175a143719741
private theorem box27686_25_gram465_checked : box27686_25_gram465.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram464_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram465_run (by decide +kernel)

private def box27686_25_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram464_right.bind (run row27686Orientation.signs 32 0xb493b473b7637653b36263527632b281321063b996b8b398b19852b6b284b573b27382735273217387a1b781b481847142318621984021303210b398b198b1849174b19397838273817321738073615287a1847153714031984021303210b3988493527381732173637287a175a1847153714371984021303210))).map Grid.toRows)
private def box27686_25_gram466_run0 : Option (Grid 12) := box27686_25_gram466_run0Rows.map Grid.ofRows
private theorem box27686_25_gram466_run0_eq : (box27686_25_gram464_right.bind (run row27686Orientation.signs 32 0xb493b473b7637653b36263527632b281321063b996b8b398b19852b6b284b573b27382735273217387a1b781b481847142318621984021303210b398b198b1849174b19397838273817321738073615287a1847153714031984021303210b3988493527381732173637287a175a1847153714371984021303210)) = box27686_25_gram466_run0 := by decide +kernel

private def box27686_25_gram466_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram466_run0.bind (run row27686Orientation.signs 29 0xb493b473b7637653b36263527632b281321063b996b8b398b19852b6b284b573b27382735273217387a1b781b481847142318621984021303210))).map Grid.toRows)
private def box27686_25_gram466_run32 : Option (Grid 12) := box27686_25_gram466_run32Rows.map Grid.ofRows
private theorem box27686_25_gram466_run32_eq : (box27686_25_gram466_run0.bind (run row27686Orientation.signs 29 0xb493b473b7637653b36263527632b281321063b996b8b398b19852b6b284b573b27382735273217387a1b781b481847142318621984021303210)) = box27686_25_gram466_run32 := by decide +kernel

private theorem box27686_25_gram466_run : box27686_25_gram464_right.bind (run row27686Orientation.signs 61 0xb493b473b7637653b36263527632b281321063b996b8b398b19852b6b284b573b27382735273217387a1b781b481847142318621984021303210b398b198b1849174b19397838273817321738073615287a1847153714031984021303210b3988493527381732173637287a175a1847153714371984021303210) = box27686_25_gram466_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0xb493b473b7637653b36263527632b281321063b996b8b398b19852b6b284b573b27382735273217387a1b781b481847142318621984021303210b398b198b1849174b19397838273817321738073615287a1847153714031984021303210b3988493527381732173637287a175a1847153714371984021303210 box27686_25_gram466_run0_eq (box27686_25_gram466_run32_eq)

def box27686_25_gram466 : Tree 12 := .close 61 0xb493b473b7637653b36263527632b281321063b996b8b398b19852b6b284b573b27382735273217387a1b781b481847142318621984021303210b398b198b1849174b19397838273817321738073615287a1847153714031984021303210b3988493527381732173637287a175a1847153714371984021303210
private theorem box27686_25_gram466_checked : box27686_25_gram466.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram464_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram466_run (by decide +kernel)

def box27686_25_gram464 : Tree 12 := .split 38 0x2173807387a1809184719031849021303210b398b7949174978391738173217387a1213098103210917497838173217387a181738073703287a198408471403184738173807387a143717031 1 7 (-61157902896872) box27686_25_gram465 box27686_25_gram466
private theorem box27686_25_gram464_checked : box27686_25_gram464.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram460_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram464_run box27686_25_gram464_left_eq box27686_25_gram464_right_eq box27686_25_gram465_checked box27686_25_gram466_checked

def box27686_25_gram460 : Tree 12 := .split 5 0x43a7817387a175a1a471 3 7 (7877775931097) box27686_25_gram461 box27686_25_gram464
theorem box27686_25_gram460_checked : box27686_25_gram460.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram459_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram460_run box27686_25_gram460_left_eq box27686_25_gram460_right_eq box27686_25_gram461_checked box27686_25_gram464_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
