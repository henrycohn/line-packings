module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram862_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_19_gram863_run0 : Option (Grid 12) := box27686_19_gram863_run0Rows.map Grid.ofRows
private theorem box27686_19_gram863_run0_eq : (box27686_19_gram862_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_19_gram863_run0 := by decide +kernel

private theorem box27686_19_gram863_run : box27686_19_gram862_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_19_gram863_run0 :=
  box27686_19_gram863_run0_eq

private def box27686_19_gram863_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram863_run0 0 0 3 7 (76643224788993) false).map Grid.toRows)
private def box27686_19_gram863_left : Option (Grid 12) := box27686_19_gram863_leftRows.map Grid.ofRows
private theorem box27686_19_gram863_left_eq : splitChild? row27686Orientation.signs box27686_19_gram863_run0 0 0 3 7 (76643224788993) false = box27686_19_gram863_left := by decide +kernel

private def box27686_19_gram863_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram863_run0 0 0 3 7 (76643224788993) true).map Grid.toRows)
private def box27686_19_gram863_right : Option (Grid 12) := box27686_19_gram863_rightRows.map Grid.ofRows
private theorem box27686_19_gram863_right_eq : splitChild? row27686Orientation.signs box27686_19_gram863_run0 0 0 3 7 (76643224788993) true = box27686_19_gram863_right := by decide +kernel

private def box27686_19_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram863_left.bind (run row27686Orientation.signs 11 0x84a797837653637287a198308173807387a132707031))).map Grid.toRows)
private def box27686_19_gram864_run0 : Option (Grid 12) := box27686_19_gram864_run0Rows.map Grid.ofRows
private theorem box27686_19_gram864_run0_eq : (box27686_19_gram863_left.bind (run row27686Orientation.signs 11 0x84a797837653637287a198308173807387a132707031)) = box27686_19_gram864_run0 := by decide +kernel

private theorem box27686_19_gram864_run : box27686_19_gram863_left.bind (run row27686Orientation.signs 11 0x84a797837653637287a198308173807387a132707031) = box27686_19_gram864_run0 :=
  box27686_19_gram864_run0_eq

private def box27686_19_gram864_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram864_run0 0 0 1 7 (-35337628032461) false).map Grid.toRows)
private def box27686_19_gram864_left : Option (Grid 12) := box27686_19_gram864_leftRows.map Grid.ofRows
private theorem box27686_19_gram864_left_eq : splitChild? row27686Orientation.signs box27686_19_gram864_run0 0 0 1 7 (-35337628032461) false = box27686_19_gram864_left := by decide +kernel

private def box27686_19_gram864_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram864_run0 0 0 1 7 (-35337628032461) true).map Grid.toRows)
private def box27686_19_gram864_right : Option (Grid 12) := box27686_19_gram864_rightRows.map Grid.ofRows
private theorem box27686_19_gram864_right_eq : splitChild? row27686Orientation.signs box27686_19_gram864_run0 0 0 1 7 (-35337628032461) true = box27686_19_gram864_right := by decide +kernel

private def box27686_19_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram864_left.bind (run row27686Orientation.signs 12 0x81948193918398718471849091749173817387a184a1a471))).map Grid.toRows)
private def box27686_19_gram865_run0 : Option (Grid 12) := box27686_19_gram865_run0Rows.map Grid.ofRows
private theorem box27686_19_gram865_run0_eq : (box27686_19_gram864_left.bind (run row27686Orientation.signs 12 0x81948193918398718471849091749173817387a184a1a471)) = box27686_19_gram865_run0 := by decide +kernel

private theorem box27686_19_gram865_run : box27686_19_gram864_left.bind (run row27686Orientation.signs 12 0x81948193918398718471849091749173817387a184a1a471) = box27686_19_gram865_run0 :=
  box27686_19_gram865_run0_eq

def box27686_19_gram865 : Tree 12 := .close 12 0x81948193918398718471849091749173817387a184a1a471
private theorem box27686_19_gram865_checked : box27686_19_gram865.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram864_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram865_run (by decide +kernel)

private def box27686_19_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram864_right.bind (run row27686Orientation.signs 32 0x32103287218782b6b28586735263b253638782b6b5865286b2768673827363727632b78185416370321063876087b1848573763287a184902130321063a89840864021303210608764a581738073a6537653637287a184a140818490984021303210b783b18352738173217380737653637287a184a1a671849021303210b3a884a781732173607287a175a1a4715471a37153714071754170312130))).map Grid.toRows)
private def box27686_19_gram866_run0 : Option (Grid 12) := box27686_19_gram866_run0Rows.map Grid.ofRows
private theorem box27686_19_gram866_run0_eq : (box27686_19_gram864_right.bind (run row27686Orientation.signs 32 0x32103287218782b6b28586735263b253638782b6b5865286b2768673827363727632b78185416370321063876087b1848573763287a184902130321063a89840864021303210608764a581738073a6537653637287a184a140818490984021303210b783b18352738173217380737653637287a184a1a671849021303210b3a884a781732173607287a175a1a4715471a37153714071754170312130)) = box27686_19_gram866_run0 := by decide +kernel

private def box27686_19_gram866_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram866_run0.bind (run row27686Orientation.signs 32 0x32103287218782b6b28586735263b253638782b6b5865286b2768673827363727632b78185416370321063876087b1848573763287a184902130321063a89840864021303210608764a581738073a6537653637287a184a140818490))).map Grid.toRows)
private def box27686_19_gram866_run32 : Option (Grid 12) := box27686_19_gram866_run32Rows.map Grid.ofRows
private theorem box27686_19_gram866_run32_eq : (box27686_19_gram866_run0.bind (run row27686Orientation.signs 32 0x32103287218782b6b28586735263b253638782b6b5865286b2768673827363727632b78185416370321063876087b1848573763287a184902130321063a89840864021303210608764a581738073a6537653637287a184a140818490)) = box27686_19_gram866_run32 := by decide +kernel

private def box27686_19_gram866_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram866_run32.bind (run row27686Orientation.signs 14 0x32103287218782b6b28586735263b253638782b6b5865286b2768673))).map Grid.toRows)
private def box27686_19_gram866_run64 : Option (Grid 12) := box27686_19_gram866_run64Rows.map Grid.ofRows
private theorem box27686_19_gram866_run64_eq : (box27686_19_gram866_run32.bind (run row27686Orientation.signs 14 0x32103287218782b6b28586735263b253638782b6b5865286b2768673)) = box27686_19_gram866_run64 := by decide +kernel

private theorem box27686_19_gram866_run : box27686_19_gram864_right.bind (run row27686Orientation.signs 78 0x32103287218782b6b28586735263b253638782b6b5865286b2768673827363727632b78185416370321063876087b1848573763287a184902130321063a89840864021303210608764a581738073a6537653637287a184a140818490984021303210b783b18352738173217380737653637287a184a1a671849021303210b3a884a781732173607287a175a1a4715471a37153714071754170312130) = box27686_19_gram866_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x32103287218782b6b28586735263b253638782b6b5865286b2768673827363727632b78185416370321063876087b1848573763287a184902130321063a89840864021303210608764a581738073a6537653637287a184a140818490984021303210b783b18352738173217380737653637287a184a1a671849021303210b3a884a781732173607287a175a1a4715471a37153714071754170312130 box27686_19_gram866_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x32103287218782b6b28586735263b253638782b6b5865286b2768673827363727632b78185416370321063876087b1848573763287a184902130321063a89840864021303210608764a581738073a6537653637287a184a140818490 box27686_19_gram866_run32_eq (box27686_19_gram866_run64_eq))

def box27686_19_gram866 : Tree 12 := .close 78 0x32103287218782b6b28586735263b253638782b6b5865286b2768673827363727632b78185416370321063876087b1848573763287a184902130321063a89840864021303210608764a581738073a6537653637287a184a140818490984021303210b783b18352738173217380737653637287a184a1a671849021303210b3a884a781732173607287a175a1a4715471a37153714071754170312130
private theorem box27686_19_gram866_checked : box27686_19_gram866.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram864_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram866_run (by decide +kernel)

def box27686_19_gram864 : Tree 12 := .split 11 0x84a797837653637287a198308173807387a132707031 1 7 (-35337628032461) box27686_19_gram865 box27686_19_gram866
private theorem box27686_19_gram864_checked : box27686_19_gram864.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram863_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram864_run box27686_19_gram864_left_eq box27686_19_gram864_right_eq box27686_19_gram865_checked box27686_19_gram866_checked

private def box27686_19_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram863_right.bind (run row27686Orientation.signs 7 0x983080737653637287a132707031))).map Grid.toRows)
private def box27686_19_gram867_run0 : Option (Grid 12) := box27686_19_gram867_run0Rows.map Grid.ofRows
private theorem box27686_19_gram867_run0_eq : (box27686_19_gram863_right.bind (run row27686Orientation.signs 7 0x983080737653637287a132707031)) = box27686_19_gram867_run0 := by decide +kernel

private theorem box27686_19_gram867_run : box27686_19_gram863_right.bind (run row27686Orientation.signs 7 0x983080737653637287a132707031) = box27686_19_gram867_run0 :=
  box27686_19_gram867_run0_eq

private def box27686_19_gram867_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram867_run0 0 0 1 7 (-35337628032461) false).map Grid.toRows)
private def box27686_19_gram867_left : Option (Grid 12) := box27686_19_gram867_leftRows.map Grid.ofRows
private theorem box27686_19_gram867_left_eq : splitChild? row27686Orientation.signs box27686_19_gram867_run0 0 0 1 7 (-35337628032461) false = box27686_19_gram867_left := by decide +kernel

private def box27686_19_gram867_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram867_run0 0 0 1 7 (-35337628032461) true).map Grid.toRows)
private def box27686_19_gram867_right : Option (Grid 12) := box27686_19_gram867_rightRows.map Grid.ofRows
private theorem box27686_19_gram867_right_eq : splitChild? row27686Orientation.signs box27686_19_gram867_run0 0 0 1 7 (-35337628032461) true = box27686_19_gram867_right := by decide +kernel

private def box27686_19_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram867_left.bind (run row27686Orientation.signs 16 0x9871974171949174819397839183817387a19180981091749783817380737031))).map Grid.toRows)
private def box27686_19_gram868_run0 : Option (Grid 12) := box27686_19_gram868_run0Rows.map Grid.ofRows
private theorem box27686_19_gram868_run0_eq : (box27686_19_gram867_left.bind (run row27686Orientation.signs 16 0x9871974171949174819397839183817387a19180981091749783817380737031)) = box27686_19_gram868_run0 := by decide +kernel

private theorem box27686_19_gram868_run : box27686_19_gram867_left.bind (run row27686Orientation.signs 16 0x9871974171949174819397839183817387a19180981091749783817380737031) = box27686_19_gram868_run0 :=
  box27686_19_gram868_run0_eq

def box27686_19_gram868 : Tree 12 := .close 16 0x9871974171949174819397839183817387a19180981091749783817380737031
private theorem box27686_19_gram868_checked : box27686_19_gram868.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram867_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram868_run (by decide +kernel)

private def box27686_19_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram867_right.bind (run row27686Orientation.signs 23 0x847364a5a653765387a1849063707653327063203210b3a8817321736072a4715471a37153714371407175417031))).map Grid.toRows)
private def box27686_19_gram869_run0 : Option (Grid 12) := box27686_19_gram869_run0Rows.map Grid.ofRows
private theorem box27686_19_gram869_run0_eq : (box27686_19_gram867_right.bind (run row27686Orientation.signs 23 0x847364a5a653765387a1849063707653327063203210b3a8817321736072a4715471a37153714371407175417031)) = box27686_19_gram869_run0 := by decide +kernel

private theorem box27686_19_gram869_run : box27686_19_gram867_right.bind (run row27686Orientation.signs 23 0x847364a5a653765387a1849063707653327063203210b3a8817321736072a4715471a37153714371407175417031) = box27686_19_gram869_run0 :=
  box27686_19_gram869_run0_eq

private def box27686_19_gram869_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram869_run0 0 0 1 10 (35337628032460) false).map Grid.toRows)
private def box27686_19_gram869_left : Option (Grid 12) := box27686_19_gram869_leftRows.map Grid.ofRows
private theorem box27686_19_gram869_left_eq : splitChild? row27686Orientation.signs box27686_19_gram869_run0 0 0 1 10 (35337628032460) false = box27686_19_gram869_left := by decide +kernel

private def box27686_19_gram869_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram869_run0 0 0 1 10 (35337628032460) true).map Grid.toRows)
private def box27686_19_gram869_right : Option (Grid 12) := box27686_19_gram869_rightRows.map Grid.ofRows
private theorem box27686_19_gram869_right_eq : splitChild? row27686Orientation.signs box27686_19_gram869_run0 0 0 1 10 (35337628032460) true = box27686_19_gram869_right := by decide +kernel

private def box27686_19_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram869_left.bind (run row27686Orientation.signs 32 0x98b69653954198408640634096b86387608764a5957497839183a653763287a184a140815371a4517541849091806370984086406387608764a5637581738073a653765387a175a184a154a1a471a371a45163708640))).map Grid.toRows)
private def box27686_19_gram870_run0 : Option (Grid 12) := box27686_19_gram870_run0Rows.map Grid.ofRows
private theorem box27686_19_gram870_run0_eq : (box27686_19_gram869_left.bind (run row27686Orientation.signs 32 0x98b69653954198408640634096b86387608764a5957497839183a653763287a184a140815371a4517541849091806370984086406387608764a5637581738073a653765387a175a184a154a1a471a371a45163708640)) = box27686_19_gram870_run0 := by decide +kernel

private def box27686_19_gram870_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram870_run0.bind (run row27686Orientation.signs 11 0x98b69653954198408640634096b86387608764a59574))).map Grid.toRows)
private def box27686_19_gram870_run32 : Option (Grid 12) := box27686_19_gram870_run32Rows.map Grid.ofRows
private theorem box27686_19_gram870_run32_eq : (box27686_19_gram870_run0.bind (run row27686Orientation.signs 11 0x98b69653954198408640634096b86387608764a59574)) = box27686_19_gram870_run32 := by decide +kernel

private theorem box27686_19_gram870_run : box27686_19_gram869_left.bind (run row27686Orientation.signs 43 0x98b69653954198408640634096b86387608764a5957497839183a653763287a184a140815371a4517541849091806370984086406387608764a5637581738073a653765387a175a184a154a1a471a371a45163708640) = box27686_19_gram870_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x98b69653954198408640634096b86387608764a5957497839183a653763287a184a140815371a4517541849091806370984086406387608764a5637581738073a653765387a175a184a154a1a471a371a45163708640 box27686_19_gram870_run0_eq (box27686_19_gram870_run32_eq)

def box27686_19_gram870 : Tree 12 := .close 43 0x98b69653954198408640634096b86387608764a5957497839183a653763287a184a140815371a4517541849091806370984086406387608764a5637581738073a653765387a175a184a154a1a471a371a45163708640
private theorem box27686_19_gram870_checked : box27686_19_gram870.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram869_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram870_run (by decide +kernel)

private def box27686_19_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram869_right.bind (run row27686Orientation.signs 32 0x32103287218782b6b2852180864082b65286857382738073b25387a140816490864096b8b586528664a585738273a65385a184a140818490637098408640608764a552738173a65376534081857154715371849063708073765387a175a184a1a471a3716370))).map Grid.toRows)
private def box27686_19_gram871_run0 : Option (Grid 12) := box27686_19_gram871_run0Rows.map Grid.ofRows
private theorem box27686_19_gram871_run0_eq : (box27686_19_gram869_right.bind (run row27686Orientation.signs 32 0x32103287218782b6b2852180864082b65286857382738073b25387a140816490864096b8b586528664a585738273a65385a184a140818490637098408640608764a552738173a65376534081857154715371849063708073765387a175a184a1a471a3716370)) = box27686_19_gram871_run0 := by decide +kernel

private def box27686_19_gram871_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram871_run0.bind (run row27686Orientation.signs 19 0x32103287218782b6b2852180864082b65286857382738073b25387a140816490864096b8b586))).map Grid.toRows)
private def box27686_19_gram871_run32 : Option (Grid 12) := box27686_19_gram871_run32Rows.map Grid.ofRows
private theorem box27686_19_gram871_run32_eq : (box27686_19_gram871_run0.bind (run row27686Orientation.signs 19 0x32103287218782b6b2852180864082b65286857382738073b25387a140816490864096b8b586)) = box27686_19_gram871_run32 := by decide +kernel

private theorem box27686_19_gram871_run : box27686_19_gram869_right.bind (run row27686Orientation.signs 51 0x32103287218782b6b2852180864082b65286857382738073b25387a140816490864096b8b586528664a585738273a65385a184a140818490637098408640608764a552738173a65376534081857154715371849063708073765387a175a184a1a471a3716370) = box27686_19_gram871_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x32103287218782b6b2852180864082b65286857382738073b25387a140816490864096b8b586528664a585738273a65385a184a140818490637098408640608764a552738173a65376534081857154715371849063708073765387a175a184a1a471a3716370 box27686_19_gram871_run0_eq (box27686_19_gram871_run32_eq)

def box27686_19_gram871 : Tree 12 := .close 51 0x32103287218782b6b2852180864082b65286857382738073b25387a140816490864096b8b586528664a585738273a65385a184a140818490637098408640608764a552738173a65376534081857154715371849063708073765387a175a184a1a471a3716370
private theorem box27686_19_gram871_checked : box27686_19_gram871.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram869_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram871_run (by decide +kernel)

def box27686_19_gram869 : Tree 12 := .split 23 0x847364a5a653765387a1849063707653327063203210b3a8817321736072a4715471a37153714371407175417031 1 10 (35337628032460) box27686_19_gram870 box27686_19_gram871
private theorem box27686_19_gram869_checked : box27686_19_gram869.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram867_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram869_run box27686_19_gram869_left_eq box27686_19_gram869_right_eq box27686_19_gram870_checked box27686_19_gram871_checked

def box27686_19_gram867 : Tree 12 := .split 7 0x983080737653637287a132707031 1 7 (-35337628032461) box27686_19_gram868 box27686_19_gram869
private theorem box27686_19_gram867_checked : box27686_19_gram867.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram863_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram867_run box27686_19_gram867_left_eq box27686_19_gram867_right_eq box27686_19_gram868_checked box27686_19_gram869_checked

def box27686_19_gram863 : Tree 12 := .split 2 0x75a1a471 3 7 (76643224788993) box27686_19_gram864 box27686_19_gram867
theorem box27686_19_gram863_checked : box27686_19_gram863.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram862_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram863_run box27686_19_gram863_left_eq box27686_19_gram863_right_eq box27686_19_gram864_checked box27686_19_gram867_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
