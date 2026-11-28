module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box08.Bounds

/-! # Gram checks for row 30300 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30300_8_gram47_run : box30300_8_gram46_left.bind (run row30300Orientation.signs 0 0x0) = box30300_8_gram46_left :=
  run_from_zero row30300Orientation.signs 0 box30300_8_gram46_left

private def box30300_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram46_left 0 0 4 5 (103116809605574) false).map Grid.toRows)
private def box30300_8_gram47_left : Option (Grid 12) := box30300_8_gram47_leftRows.map Grid.ofRows
private theorem box30300_8_gram47_left_eq : splitChild? row30300Orientation.signs box30300_8_gram46_left 0 0 4 5 (103116809605574) false = box30300_8_gram47_left := by decide +kernel

private def box30300_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram46_left 0 0 4 5 (103116809605574) true).map Grid.toRows)
private def box30300_8_gram47_right : Option (Grid 12) := box30300_8_gram47_rightRows.map Grid.ofRows
private theorem box30300_8_gram47_right_eq : splitChild? row30300Orientation.signs box30300_8_gram46_left 0 0 4 5 (103116809605574) true = box30300_8_gram47_right := by decide +kernel

private def box30300_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram47_left.bind (run row30300Orientation.signs 19 0x532093b853a8a36150213120216561949654a2549254965174a5a68542652194856491546154))).map Grid.toRows)
private def box30300_8_gram48_run0 : Option (Grid 12) := box30300_8_gram48_run0Rows.map Grid.ofRows
private theorem box30300_8_gram48_run0_eq : (box30300_8_gram47_left.bind (run row30300Orientation.signs 19 0x532093b853a8a36150213120216561949654a2549254965174a5a68542652194856491546154)) = box30300_8_gram48_run0 := by decide +kernel

private theorem box30300_8_gram48_run : box30300_8_gram47_left.bind (run row30300Orientation.signs 19 0x532093b853a8a36150213120216561949654a2549254965174a5a68542652194856491546154) = box30300_8_gram48_run0 :=
  box30300_8_gram48_run0_eq

private def box30300_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram48_run0 0 0 5 6 (74671364534579) false).map Grid.toRows)
private def box30300_8_gram48_left : Option (Grid 12) := box30300_8_gram48_leftRows.map Grid.ofRows
private theorem box30300_8_gram48_left_eq : splitChild? row30300Orientation.signs box30300_8_gram48_run0 0 0 5 6 (74671364534579) false = box30300_8_gram48_left := by decide +kernel

private def box30300_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram48_run0 0 0 5 6 (74671364534579) true).map Grid.toRows)
private def box30300_8_gram48_right : Option (Grid 12) := box30300_8_gram48_rightRows.map Grid.ofRows
private theorem box30300_8_gram48_right_eq : splitChild? row30300Orientation.signs box30300_8_gram48_run0 0 0 5 6 (74671364534579) true = box30300_8_gram48_right := by decide +kernel

private def box30300_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram48_left.bind (run row30300Orientation.signs 25 0xa3b7a3655362ba61b3613210a19563853165b194a954a9425361312053a8b496a685b4654265b16531652165619485649654))).map Grid.toRows)
private def box30300_8_gram49_run0 : Option (Grid 12) := box30300_8_gram49_run0Rows.map Grid.ofRows
private theorem box30300_8_gram49_run0_eq : (box30300_8_gram48_left.bind (run row30300Orientation.signs 25 0xa3b7a3655362ba61b3613210a19563853165b194a954a9425361312053a8b496a685b4654265b16531652165619485649654)) = box30300_8_gram49_run0 := by decide +kernel

private theorem box30300_8_gram49_run : box30300_8_gram48_left.bind (run row30300Orientation.signs 25 0xa3b7a3655362ba61b3613210a19563853165b194a954a9425361312053a8b496a685b4654265b16531652165619485649654) = box30300_8_gram49_run0 :=
  box30300_8_gram49_run0_eq

def box30300_8_gram49 : Tree 12 := .close 25 0xa3b7a3655362ba61b3613210a19563853165b194a954a9425361312053a8b496a685b4654265b16531652165619485649654
private theorem box30300_8_gram49_checked : box30300_8_gram49.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram48_left = true :=
  Tree.checkToFrom_close_eq box30300_8_gram49_run (by decide +kernel)

private def box30300_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram48_right.bind (run row30300Orientation.signs 32 0x2130329893b7b3a7a3953195a985b385826585939783ba7393825362a941321087b9b398639893b7b3a7b385a365316587a3ba73938253629732321093b7b3a797b5b3856385a365316575a472a4ba739382536274323210b3a7b3856385a3654365316572a4438253627432ba61321053a872b6a195a3654365b265316572a4b194a9549254a94293615361312053a8b598b298a68574658265426531652165619498648564a6549654))).map Grid.toRows)
private def box30300_8_gram50_run0 : Option (Grid 12) := box30300_8_gram50_run0Rows.map Grid.ofRows
private theorem box30300_8_gram50_run0_eq : (box30300_8_gram48_right.bind (run row30300Orientation.signs 32 0x2130329893b7b3a7a3953195a985b385826585939783ba7393825362a941321087b9b398639893b7b3a7b385a365316587a3ba73938253629732321093b7b3a797b5b3856385a365316575a472a4ba739382536274323210b3a7b3856385a3654365316572a4438253627432ba61321053a872b6a195a3654365b265316572a4b194a9549254a94293615361312053a8b598b298a68574658265426531652165619498648564a6549654)) = box30300_8_gram50_run0 := by decide +kernel

private def box30300_8_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram50_run0.bind (run row30300Orientation.signs 32 0x2130329893b7b3a7a3953195a985b385826585939783ba7393825362a941321087b9b398639893b7b3a7b385a365316587a3ba73938253629732321093b7b3a797b5b3856385a365316575a472a4ba739382536274323210b3a7b3856385a3654365316572a443825362))).map Grid.toRows)
private def box30300_8_gram50_run32 : Option (Grid 12) := box30300_8_gram50_run32Rows.map Grid.ofRows
private theorem box30300_8_gram50_run32_eq : (box30300_8_gram50_run0.bind (run row30300Orientation.signs 32 0x2130329893b7b3a7a3953195a985b385826585939783ba7393825362a941321087b9b398639893b7b3a7b385a365316587a3ba73938253629732321093b7b3a797b5b3856385a365316575a472a4ba739382536274323210b3a7b3856385a3654365316572a443825362)) = box30300_8_gram50_run32 := by decide +kernel

private def box30300_8_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram50_run32.bind (run row30300Orientation.signs 21 0x2130329893b7b3a7a3953195a985b385826585939783ba7393825362a941321087b9b398639893b7b3a7))).map Grid.toRows)
private def box30300_8_gram50_run64 : Option (Grid 12) := box30300_8_gram50_run64Rows.map Grid.ofRows
private theorem box30300_8_gram50_run64_eq : (box30300_8_gram50_run32.bind (run row30300Orientation.signs 21 0x2130329893b7b3a7a3953195a985b385826585939783ba7393825362a941321087b9b398639893b7b3a7)) = box30300_8_gram50_run64 := by decide +kernel

private theorem box30300_8_gram50_run : box30300_8_gram48_right.bind (run row30300Orientation.signs 85 0x2130329893b7b3a7a3953195a985b385826585939783ba7393825362a941321087b9b398639893b7b3a7b385a365316587a3ba73938253629732321093b7b3a797b5b3856385a365316575a472a4ba739382536274323210b3a7b3856385a3654365316572a4438253627432ba61321053a872b6a195a3654365b265316572a4b194a9549254a94293615361312053a8b598b298a68574658265426531652165619498648564a6549654) = box30300_8_gram50_run64 :=
  run_from_eq row30300Orientation.signs 32 53 0x2130329893b7b3a7a3953195a985b385826585939783ba7393825362a941321087b9b398639893b7b3a7b385a365316587a3ba73938253629732321093b7b3a797b5b3856385a365316575a472a4ba739382536274323210b3a7b3856385a3654365316572a4438253627432ba61321053a872b6a195a3654365b265316572a4b194a9549254a94293615361312053a8b598b298a68574658265426531652165619498648564a6549654 box30300_8_gram50_run0_eq (run_from_eq row30300Orientation.signs 32 21 0x2130329893b7b3a7a3953195a985b385826585939783ba7393825362a941321087b9b398639893b7b3a7b385a365316587a3ba73938253629732321093b7b3a797b5b3856385a365316575a472a4ba739382536274323210b3a7b3856385a3654365316572a443825362 box30300_8_gram50_run32_eq (box30300_8_gram50_run64_eq))

def box30300_8_gram50 : Tree 12 := .close 85 0x2130329893b7b3a7a3953195a985b385826585939783ba7393825362a941321087b9b398639893b7b3a7b385a365316587a3ba73938253629732321093b7b3a797b5b3856385a365316575a472a4ba739382536274323210b3a7b3856385a3654365316572a4438253627432ba61321053a872b6a195a3654365b265316572a4b194a9549254a94293615361312053a8b598b298a68574658265426531652165619498648564a6549654
private theorem box30300_8_gram50_checked : box30300_8_gram50.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram48_right = true :=
  Tree.checkToFrom_close_eq box30300_8_gram50_run (by decide +kernel)

def box30300_8_gram48 : Tree 12 := .split 19 0x532093b853a8a36150213120216561949654a2549254965174a5a68542652194856491546154 5 6 (74671364534579) box30300_8_gram49 box30300_8_gram50
private theorem box30300_8_gram48_checked : box30300_8_gram48.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram47_left = true :=
  Tree.checkToFrom_split_eq box30300_8_gram48_run box30300_8_gram48_left_eq box30300_8_gram48_right_eq box30300_8_gram49_checked box30300_8_gram50_checked

private def box30300_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram47_right.bind (run row30300Orientation.signs 12 0xa6b1ba61b1945320b4652194a954a654a254915461545041))).map Grid.toRows)
private def box30300_8_gram51_run0 : Option (Grid 12) := box30300_8_gram51_run0Rows.map Grid.ofRows
private theorem box30300_8_gram51_run0_eq : (box30300_8_gram47_right.bind (run row30300Orientation.signs 12 0xa6b1ba61b1945320b4652194a954a654a254915461545041)) = box30300_8_gram51_run0 := by decide +kernel

private theorem box30300_8_gram51_run : box30300_8_gram47_right.bind (run row30300Orientation.signs 12 0xa6b1ba61b1945320b4652194a954a654a254915461545041) = box30300_8_gram51_run0 :=
  box30300_8_gram51_run0_eq

private def box30300_8_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram51_run0 0 0 5 6 (74671364534579) false).map Grid.toRows)
private def box30300_8_gram51_left : Option (Grid 12) := box30300_8_gram51_leftRows.map Grid.ofRows
private theorem box30300_8_gram51_left_eq : splitChild? row30300Orientation.signs box30300_8_gram51_run0 0 0 5 6 (74671364534579) false = box30300_8_gram51_left := by decide +kernel

private def box30300_8_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram51_run0 0 0 5 6 (74671364534579) true).map Grid.toRows)
private def box30300_8_gram51_right : Option (Grid 12) := box30300_8_gram51_rightRows.map Grid.ofRows
private theorem box30300_8_gram51_right_eq : splitChild? row30300Orientation.signs box30300_8_gram51_run0 0 0 5 6 (74671364534579) true = box30300_8_gram51_right := by decide +kernel

private def box30300_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram51_left.bind (run row30300Orientation.signs 32 0x932121303120329893b731a77196b376a1957163a94276b171967195a265758371839732a6b187b976b972a4973274b993b772a49732743293b7b3a797b5b38575a472a443827432a3619361321075baa1954365316572a4b194a942a6b1ba61536174b953a872b697b5a195b465b265a2653165b1949254a942a361925153203120321075bab598b298b4969386a6857465a26582654265b165816531652165619498648564965453629651))).map Grid.toRows)
private def box30300_8_gram52_run0 : Option (Grid 12) := box30300_8_gram52_run0Rows.map Grid.ofRows
private theorem box30300_8_gram52_run0_eq : (box30300_8_gram51_left.bind (run row30300Orientation.signs 32 0x932121303120329893b731a77196b376a1957163a94276b171967195a265758371839732a6b187b976b972a4973274b993b772a49732743293b7b3a797b5b38575a472a443827432a3619361321075baa1954365316572a4b194a942a6b1ba61536174b953a872b697b5a195b465b265a2653165b1949254a942a361925153203120321075bab598b298b4969386a6857465a26582654265b165816531652165619498648564965453629651)) = box30300_8_gram52_run0 := by decide +kernel

private def box30300_8_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram52_run0.bind (run row30300Orientation.signs 32 0x932121303120329893b731a77196b376a1957163a94276b171967195a265758371839732a6b187b976b972a4973274b993b772a49732743293b7b3a797b5b38575a472a443827432a3619361321075baa1954365316572a4b194a942a6b1ba61536174b953a872b697b5a195))).map Grid.toRows)
private def box30300_8_gram52_run32 : Option (Grid 12) := box30300_8_gram52_run32Rows.map Grid.ofRows
private theorem box30300_8_gram52_run32_eq : (box30300_8_gram52_run0.bind (run row30300Orientation.signs 32 0x932121303120329893b731a77196b376a1957163a94276b171967195a265758371839732a6b187b976b972a4973274b993b772a49732743293b7b3a797b5b38575a472a443827432a3619361321075baa1954365316572a4b194a942a6b1ba61536174b953a872b697b5a195)) = box30300_8_gram52_run32 := by decide +kernel

private def box30300_8_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram52_run32.bind (run row30300Orientation.signs 22 0x932121303120329893b731a77196b376a1957163a94276b171967195a265758371839732a6b187b976b972a4))).map Grid.toRows)
private def box30300_8_gram52_run64 : Option (Grid 12) := box30300_8_gram52_run64Rows.map Grid.ofRows
private theorem box30300_8_gram52_run64_eq : (box30300_8_gram52_run32.bind (run row30300Orientation.signs 22 0x932121303120329893b731a77196b376a1957163a94276b171967195a265758371839732a6b187b976b972a4)) = box30300_8_gram52_run64 := by decide +kernel

private theorem box30300_8_gram52_run : box30300_8_gram51_left.bind (run row30300Orientation.signs 86 0x932121303120329893b731a77196b376a1957163a94276b171967195a265758371839732a6b187b976b972a4973274b993b772a49732743293b7b3a797b5b38575a472a443827432a3619361321075baa1954365316572a4b194a942a6b1ba61536174b953a872b697b5a195b465b265a2653165b1949254a942a361925153203120321075bab598b298b4969386a6857465a26582654265b165816531652165619498648564965453629651) = box30300_8_gram52_run64 :=
  run_from_eq row30300Orientation.signs 32 54 0x932121303120329893b731a77196b376a1957163a94276b171967195a265758371839732a6b187b976b972a4973274b993b772a49732743293b7b3a797b5b38575a472a443827432a3619361321075baa1954365316572a4b194a942a6b1ba61536174b953a872b697b5a195b465b265a2653165b1949254a942a361925153203120321075bab598b298b4969386a6857465a26582654265b165816531652165619498648564965453629651 box30300_8_gram52_run0_eq (run_from_eq row30300Orientation.signs 32 22 0x932121303120329893b731a77196b376a1957163a94276b171967195a265758371839732a6b187b976b972a4973274b993b772a49732743293b7b3a797b5b38575a472a443827432a3619361321075baa1954365316572a4b194a942a6b1ba61536174b953a872b697b5a195 box30300_8_gram52_run32_eq (box30300_8_gram52_run64_eq))

def box30300_8_gram52 : Tree 12 := .close 86 0x932121303120329893b731a77196b376a1957163a94276b171967195a265758371839732a6b187b976b972a4973274b993b772a49732743293b7b3a797b5b38575a472a443827432a3619361321075baa1954365316572a4b194a942a6b1ba61536174b953a872b697b5a195b465b265a2653165b1949254a942a361925153203120321075bab598b298b4969386a6857465a26582654265b165816531652165619498648564965453629651
private theorem box30300_8_gram52_checked : box30300_8_gram52.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram51_left = true :=
  Tree.checkToFrom_close_eq box30300_8_gram52_run (by decide +kernel)

private def box30300_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram51_right.bind (run row30300Orientation.signs 8 0xa361532093b8a2655021312021656154))).map Grid.toRows)
private def box30300_8_gram53_run0 : Option (Grid 12) := box30300_8_gram53_run0Rows.map Grid.ofRows
private theorem box30300_8_gram53_run0_eq : (box30300_8_gram51_right.bind (run row30300Orientation.signs 8 0xa361532093b8a2655021312021656154)) = box30300_8_gram53_run0 := by decide +kernel

private theorem box30300_8_gram53_run : box30300_8_gram51_right.bind (run row30300Orientation.signs 8 0xa361532093b8a2655021312021656154) = box30300_8_gram53_run0 :=
  box30300_8_gram53_run0_eq

private def box30300_8_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram53_run0 0 0 4 5 (108894364977537) false).map Grid.toRows)
private def box30300_8_gram53_left : Option (Grid 12) := box30300_8_gram53_leftRows.map Grid.ofRows
private theorem box30300_8_gram53_left_eq : splitChild? row30300Orientation.signs box30300_8_gram53_run0 0 0 4 5 (108894364977537) false = box30300_8_gram53_left := by decide +kernel

private def box30300_8_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram53_run0 0 0 4 5 (108894364977537) true).map Grid.toRows)
private def box30300_8_gram53_right : Option (Grid 12) := box30300_8_gram53_rightRows.map Grid.ofRows
private theorem box30300_8_gram53_right_eq : splitChild? row30300Orientation.signs box30300_8_gram53_run0 0 0 4 5 (108894364977537) true = box30300_8_gram53_right := by decide +kernel

private def box30300_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram53_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b3859732a36193615361321093b7b3a772b697b5a195b265316572a4a9549254a942b361a361312075ba53a8b598b29874b6b496a6858265426581652165b1946194986485649654a1549154))).map Grid.toRows)
private def box30300_8_gram54_run0 : Option (Grid 12) := box30300_8_gram54_run0Rows.map Grid.ofRows
private theorem box30300_8_gram54_run0_eq : (box30300_8_gram53_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b3859732a36193615361321093b7b3a772b697b5a195b265316572a4a9549254a942b361a361312075ba53a8b598b29874b6b496a6858265426581652165b1946194986485649654a1549154)) = box30300_8_gram54_run0 := by decide +kernel

private def box30300_8_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram54_run0.bind (run row30300Orientation.signs 11 0x32103298319893b7b3a7b3859732a361936153613210))).map Grid.toRows)
private def box30300_8_gram54_run32 : Option (Grid 12) := box30300_8_gram54_run32Rows.map Grid.ofRows
private theorem box30300_8_gram54_run32_eq : (box30300_8_gram54_run0.bind (run row30300Orientation.signs 11 0x32103298319893b7b3a7b3859732a361936153613210)) = box30300_8_gram54_run32 := by decide +kernel

private theorem box30300_8_gram54_run : box30300_8_gram53_left.bind (run row30300Orientation.signs 43 0x32103298319893b7b3a7b3859732a36193615361321093b7b3a772b697b5a195b265316572a4a9549254a942b361a361312075ba53a8b598b29874b6b496a6858265426581652165b1946194986485649654a1549154) = box30300_8_gram54_run32 :=
  run_from_eq row30300Orientation.signs 32 11 0x32103298319893b7b3a7b3859732a36193615361321093b7b3a772b697b5a195b265316572a4a9549254a942b361a361312075ba53a8b598b29874b6b496a6858265426581652165b1946194986485649654a1549154 box30300_8_gram54_run0_eq (box30300_8_gram54_run32_eq)

def box30300_8_gram54 : Tree 12 := .close 43 0x32103298319893b7b3a7b3859732a36193615361321093b7b3a772b697b5a195b265316572a4a9549254a942b361a361312075ba53a8b598b29874b6b496a6858265426581652165b1946194986485649654a1549154
private theorem box30300_8_gram54_checked : box30300_8_gram54.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram53_left = true :=
  Tree.checkToFrom_close_eq box30300_8_gram54_run (by decide +kernel)

private def box30300_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram53_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b3859732a36193615361329063a8539893b7b3a772b697b5a195b385316575a472a42194925453429042a6b1a3619361536190514051a9415021312075bab5985398b29874a5a19574654265216575a4b19461949864a95496548154a9425042a6b193619651925142513120b4657465826581652165b19421948564a6549654a254915461544251))).map Grid.toRows)
private def box30300_8_gram55_run0 : Option (Grid 12) := box30300_8_gram55_run0Rows.map Grid.ofRows
private theorem box30300_8_gram55_run0_eq : (box30300_8_gram53_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b3859732a36193615361329063a8539893b7b3a772b697b5a195b385316575a472a42194925453429042a6b1a3619361536190514051a9415021312075bab5985398b29874a5a19574654265216575a4b19461949864a95496548154a9425042a6b193619651925142513120b4657465826581652165b19421948564a6549654a254915461544251)) = box30300_8_gram55_run0 := by decide +kernel

private def box30300_8_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram55_run0.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b3859732a36193615361329063a8539893b7b3a772b697b5a195b385316575a472a42194925453429042a6b1a3619361536190514051a9415021312075bab5985398b29874a5a195))).map Grid.toRows)
private def box30300_8_gram55_run32 : Option (Grid 12) := box30300_8_gram55_run32Rows.map Grid.ofRows
private theorem box30300_8_gram55_run32_eq : (box30300_8_gram55_run0.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b3859732a36193615361329063a8539893b7b3a772b697b5a195b385316575a472a42194925453429042a6b1a3619361536190514051a9415021312075bab5985398b29874a5a195)) = box30300_8_gram55_run32 := by decide +kernel

private def box30300_8_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram55_run32.bind (run row30300Orientation.signs 9 0x32103298319893b7b3a7b3859732a3619361))).map Grid.toRows)
private def box30300_8_gram55_run64 : Option (Grid 12) := box30300_8_gram55_run64Rows.map Grid.ofRows
private theorem box30300_8_gram55_run64_eq : (box30300_8_gram55_run32.bind (run row30300Orientation.signs 9 0x32103298319893b7b3a7b3859732a3619361)) = box30300_8_gram55_run64 := by decide +kernel

private theorem box30300_8_gram55_run : box30300_8_gram53_right.bind (run row30300Orientation.signs 73 0x32103298319893b7b3a7b3859732a36193615361329063a8539893b7b3a772b697b5a195b385316575a472a42194925453429042a6b1a3619361536190514051a9415021312075bab5985398b29874a5a19574654265216575a4b19461949864a95496548154a9425042a6b193619651925142513120b4657465826581652165b19421948564a6549654a254915461544251) = box30300_8_gram55_run64 :=
  run_from_eq row30300Orientation.signs 32 41 0x32103298319893b7b3a7b3859732a36193615361329063a8539893b7b3a772b697b5a195b385316575a472a42194925453429042a6b1a3619361536190514051a9415021312075bab5985398b29874a5a19574654265216575a4b19461949864a95496548154a9425042a6b193619651925142513120b4657465826581652165b19421948564a6549654a254915461544251 box30300_8_gram55_run0_eq (run_from_eq row30300Orientation.signs 32 9 0x32103298319893b7b3a7b3859732a36193615361329063a8539893b7b3a772b697b5a195b385316575a472a42194925453429042a6b1a3619361536190514051a9415021312075bab5985398b29874a5a195 box30300_8_gram55_run32_eq (box30300_8_gram55_run64_eq))

def box30300_8_gram55 : Tree 12 := .close 73 0x32103298319893b7b3a7b3859732a36193615361329063a8539893b7b3a772b697b5a195b385316575a472a42194925453429042a6b1a3619361536190514051a9415021312075bab5985398b29874a5a19574654265216575a4b19461949864a95496548154a9425042a6b193619651925142513120b4657465826581652165b19421948564a6549654a254915461544251
private theorem box30300_8_gram55_checked : box30300_8_gram55.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram53_right = true :=
  Tree.checkToFrom_close_eq box30300_8_gram55_run (by decide +kernel)

def box30300_8_gram53 : Tree 12 := .split 8 0xa361532093b8a2655021312021656154 4 5 (108894364977537) box30300_8_gram54 box30300_8_gram55
private theorem box30300_8_gram53_checked : box30300_8_gram53.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram51_right = true :=
  Tree.checkToFrom_split_eq box30300_8_gram53_run box30300_8_gram53_left_eq box30300_8_gram53_right_eq box30300_8_gram54_checked box30300_8_gram55_checked

def box30300_8_gram51 : Tree 12 := .split 12 0xa6b1ba61b1945320b4652194a954a654a254915461545041 5 6 (74671364534579) box30300_8_gram52 box30300_8_gram53
private theorem box30300_8_gram51_checked : box30300_8_gram51.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram47_right = true :=
  Tree.checkToFrom_split_eq box30300_8_gram51_run box30300_8_gram51_left_eq box30300_8_gram51_right_eq box30300_8_gram52_checked box30300_8_gram53_checked

def box30300_8_gram47 : Tree 12 := .split 0 0x0 4 5 (103116809605574) box30300_8_gram48 box30300_8_gram51
theorem box30300_8_gram47_checked : box30300_8_gram47.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram46_left = true :=
  Tree.checkToFrom_split_eq box30300_8_gram47_run box30300_8_gram47_left_eq box30300_8_gram47_right_eq box30300_8_gram48_checked box30300_8_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
