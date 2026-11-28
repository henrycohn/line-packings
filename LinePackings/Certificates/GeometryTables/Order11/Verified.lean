module

public import LinePackings.Certificates.GeometryTables.Order11.Part000
public import LinePackings.Certificates.GeometryTables.Order11.Part001
public import LinePackings.Certificates.GeometryTables.Order11.Part002
public import LinePackings.Certificates.GeometryTables.Order11.Part003
public import LinePackings.Certificates.GeometryTables.Order11.Part004
public import LinePackings.Certificates.GeometryTables.Order11.Part005
public import LinePackings.Certificates.GeometryTables.Order11.Part006
public import LinePackings.Certificates.GeometryTables.Order11.Part007
public import LinePackings.Certificates.GeometryTables.Order11.Part008
public import LinePackings.Certificates.GeometryTables.Order11.Part009
public import LinePackings.Certificates.GeometryTables.Order11.Part010
public import LinePackings.Certificates.GeometryTables.Order11.Part011
public import LinePackings.Certificates.GeometryTables.Order11.Part012
public import LinePackings.Certificates.GeometryTables.Order11.Part013
public import LinePackings.Certificates.GeometryTables.Order11.Part014
public import LinePackings.Certificates.GeometryTables.Order11.Part015
public import LinePackings.Certificates.GeometryTables.Order11.Part016
public import LinePackings.Certificates.GeometryTables.Order11.Part017
public import LinePackings.Certificates.GeometryTables.Order11.Part018
public import LinePackings.Certificates.GeometryTables.Order11.Part019
public import LinePackings.Certificates.GeometryTables.Order11.Part020
public import LinePackings.Certificates.GeometryTables.Order11.Part021
public import LinePackings.Certificates.GeometryTables.Order11.Part022
public import LinePackings.Certificates.GeometryTables.Order11.Part023
public import LinePackings.Certificates.GeometryTables.Order11.Part024
public import LinePackings.Certificates.GeometryTables.Order11.Part025
public import LinePackings.Certificates.GeometryTables.Order11.Part026
public import LinePackings.Certificates.GeometryTables.Order11.Part027
public import LinePackings.Certificates.GeometryTables.Order11.Part028
public import LinePackings.Certificates.GeometryTables.Order11.Part029
public import LinePackings.Certificates.GeometryTables.Order11.Part030
public import LinePackings.Certificates.GeometryTables.Order11.Part031
public import LinePackings.Certificates.GeometryTables.Order11.Part032
public import LinePackings.Certificates.GeometryTables.Order11.Part033
public import LinePackings.Certificates.GeometryTables.Order11.Part034
public import LinePackings.Certificates.GeometryTables.Order11.Part035
public import LinePackings.Certificates.GeometryTables.Order11.Part036
public import LinePackings.Certificates.GeometryTables.Order11.Part037
public import LinePackings.Certificates.GeometryTables.Order11.Part038
public import LinePackings.Certificates.GeometryTables.Order11.Part039
public import LinePackings.Certificates.GeometryTables.Order11.Part040
public import LinePackings.Certificates.GeometryTables.Order11.Part041
public import LinePackings.Certificates.GeometryTables.Order11.Part042
public import LinePackings.Certificates.GeometryTables.Order11.Part043
public import LinePackings.Certificates.GeometryTables.Order11.Part044
public import LinePackings.Certificates.GeometryTables.Order11.Part045
public import LinePackings.Certificates.GeometryTables.Order11.Part046
public import LinePackings.Certificates.GeometryTables.Order11.Part047
public import LinePackings.Certificates.GeometryTables.Order11.Part048
public import LinePackings.Certificates.GeometryTables.Order11.Part049
public import LinePackings.Certificates.GeometryTables.Order11.Part050
public import LinePackings.Certificates.GeometryTables.Order11.Part051
public import LinePackings.Certificates.GeometryTables.Order11.Part052
public import LinePackings.Certificates.GeometryTables.Order11.Part053
public import LinePackings.Certificates.GeometryTables.Order11.Part054
public import LinePackings.Certificates.GeometryTables.Order11.Part055
public import LinePackings.Certificates.GeometryTables.Order11.Part056
public import LinePackings.Certificates.GeometryTables.Order11.Part057
public import LinePackings.Certificates.GeometryTables.Order11.Part058
public import LinePackings.Certificates.GeometryTables.Order11.Part059
public import LinePackings.Certificates.GeometryTables.Order11.Part060
public import LinePackings.Certificates.GeometryTables.Order11.Part061
public import LinePackings.Certificates.GeometryTables.Order11.Part062
public import LinePackings.Certificates.GeometryTables.Order11.Part063
public import LinePackings.Certificates.GeometryTables.Order11.Part064
public import LinePackings.Certificates.GeometryTables.Order11.Part065
public import LinePackings.Certificates.GeometryTables.Order11.Part066
public import LinePackings.Certificates.GeometryTables.Order11.Part067
public import LinePackings.Certificates.GeometryTables.Order11.Part068
public import LinePackings.Certificates.GeometryTables.Order11.Part069
public import LinePackings.Certificates.GeometryTables.Order11.Part070
public import LinePackings.Certificates.GeometryTables.Order11.Part071
public import LinePackings.Certificates.GeometryTables.Order11.Part072

/-! # Every requested 11-line row has its geometric checks

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def parts : Array (Array ℕ) := #[modes0, modes1, modes2, modes3, modes4, modes5, modes6, modes7, modes8, modes9, modes10, modes11, modes12, modes13, modes14, modes15, modes16, modes17, modes18, modes19, modes20, modes21, modes22, modes23, modes24, modes25, modes26, modes27, modes28, modes29, modes30, modes31, modes32, modes33, modes34, modes35, modes36, modes37, modes38, modes39, modes40, modes41, modes42, modes43, modes44, modes45, modes46, modes47, modes48, modes49, modes50, modes51, modes52, modes53, modes54, modes55, modes56, modes57, modes58, modes59, modes60, modes61, modes62, modes63, modes64, modes65, modes66, modes67, modes68, modes69, modes70, modes71, modes72]

def mode (i : ℕ) := codeAt (parts[i / 512]?.getD #[]) (i % 512)

noncomputable def test (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (mode i)

private theorem section0 : Between test 0 512 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 0 by omega]
  exact part0 i lo hi

private theorem section1 : Between test 512 1024 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 1 by omega]
  exact part1 i lo hi

private theorem section2 : Between test 1024 1536 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 2 by omega]
  exact part2 i lo hi

private theorem section3 : Between test 1536 2048 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 3 by omega]
  exact part3 i lo hi

private theorem section4 : Between test 2048 2560 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 4 by omega]
  exact part4 i lo hi

private theorem section5 : Between test 2560 3072 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 5 by omega]
  exact part5 i lo hi

private theorem section6 : Between test 3072 3584 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 6 by omega]
  exact part6 i lo hi

private theorem section7 : Between test 3584 4096 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 7 by omega]
  exact part7 i lo hi

private theorem section8 : Between test 4096 4608 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 8 by omega]
  exact part8 i lo hi

private theorem section9 : Between test 4608 5120 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 9 by omega]
  exact part9 i lo hi

private theorem section10 : Between test 5120 5632 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 10 by omega]
  exact part10 i lo hi

private theorem section11 : Between test 5632 6144 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 11 by omega]
  exact part11 i lo hi

private theorem section12 : Between test 6144 6656 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 12 by omega]
  exact part12 i lo hi

private theorem section13 : Between test 6656 7168 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 13 by omega]
  exact part13 i lo hi

private theorem section14 : Between test 7168 7680 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 14 by omega]
  exact part14 i lo hi

private theorem section15 : Between test 7680 8192 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 15 by omega]
  exact part15 i lo hi

private theorem section16 : Between test 8192 8704 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 16 by omega]
  exact part16 i lo hi

private theorem section17 : Between test 8704 9216 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 17 by omega]
  exact part17 i lo hi

private theorem section18 : Between test 9216 9728 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 18 by omega]
  exact part18 i lo hi

private theorem section19 : Between test 9728 10240 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 19 by omega]
  exact part19 i lo hi

private theorem section20 : Between test 10240 10752 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 20 by omega]
  exact part20 i lo hi

private theorem section21 : Between test 10752 11264 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 21 by omega]
  exact part21 i lo hi

private theorem section22 : Between test 11264 11776 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 22 by omega]
  exact part22 i lo hi

private theorem section23 : Between test 11776 12288 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 23 by omega]
  exact part23 i lo hi

private theorem section24 : Between test 12288 12800 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 24 by omega]
  exact part24 i lo hi

private theorem section25 : Between test 12800 13312 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 25 by omega]
  exact part25 i lo hi

private theorem section26 : Between test 13312 13824 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 26 by omega]
  exact part26 i lo hi

private theorem section27 : Between test 13824 14336 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 27 by omega]
  exact part27 i lo hi

private theorem section28 : Between test 14336 14848 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 28 by omega]
  exact part28 i lo hi

private theorem section29 : Between test 14848 15360 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 29 by omega]
  exact part29 i lo hi

private theorem section30 : Between test 15360 15872 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 30 by omega]
  exact part30 i lo hi

private theorem section31 : Between test 15872 16384 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 31 by omega]
  exact part31 i lo hi

private theorem section32 : Between test 16384 16896 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 32 by omega]
  exact part32 i lo hi

private theorem section33 : Between test 16896 17408 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 33 by omega]
  exact part33 i lo hi

private theorem section34 : Between test 17408 17920 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 34 by omega]
  exact part34 i lo hi

private theorem section35 : Between test 17920 18432 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 35 by omega]
  exact part35 i lo hi

private theorem section36 : Between test 18432 18944 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 36 by omega]
  exact part36 i lo hi

private theorem section37 : Between test 18944 19456 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 37 by omega]
  exact part37 i lo hi

private theorem section38 : Between test 19456 19968 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 38 by omega]
  exact part38 i lo hi

private theorem section39 : Between test 19968 20480 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 39 by omega]
  exact part39 i lo hi

private theorem section40 : Between test 20480 20992 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 40 by omega]
  exact part40 i lo hi

private theorem section41 : Between test 20992 21504 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 41 by omega]
  exact part41 i lo hi

private theorem section42 : Between test 21504 22016 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 42 by omega]
  exact part42 i lo hi

private theorem section43 : Between test 22016 22528 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 43 by omega]
  exact part43 i lo hi

private theorem section44 : Between test 22528 23040 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 44 by omega]
  exact part44 i lo hi

private theorem section45 : Between test 23040 23552 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 45 by omega]
  exact part45 i lo hi

private theorem section46 : Between test 23552 24064 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 46 by omega]
  exact part46 i lo hi

private theorem section47 : Between test 24064 24576 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 47 by omega]
  exact part47 i lo hi

private theorem section48 : Between test 24576 25088 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 48 by omega]
  exact part48 i lo hi

private theorem section49 : Between test 25088 25600 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 49 by omega]
  exact part49 i lo hi

private theorem section50 : Between test 25600 26112 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 50 by omega]
  exact part50 i lo hi

private theorem section51 : Between test 26112 26624 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 51 by omega]
  exact part51 i lo hi

private theorem section52 : Between test 26624 27136 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 52 by omega]
  exact part52 i lo hi

private theorem section53 : Between test 27136 27648 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 53 by omega]
  exact part53 i lo hi

private theorem section54 : Between test 27648 28160 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 54 by omega]
  exact part54 i lo hi

private theorem section55 : Between test 28160 28672 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 55 by omega]
  exact part55 i lo hi

private theorem section56 : Between test 28672 29184 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 56 by omega]
  exact part56 i lo hi

private theorem section57 : Between test 29184 29696 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 57 by omega]
  exact part57 i lo hi

private theorem section58 : Between test 29696 30208 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 58 by omega]
  exact part58 i lo hi

private theorem section59 : Between test 30208 30720 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 59 by omega]
  exact part59 i lo hi

private theorem section60 : Between test 30720 31232 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 60 by omega]
  exact part60 i lo hi

private theorem section61 : Between test 31232 31744 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 61 by omega]
  exact part61 i lo hi

private theorem section62 : Between test 31744 32256 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 62 by omega]
  exact part62 i lo hi

private theorem section63 : Between test 32256 32768 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 63 by omega]
  exact part63 i lo hi

private theorem section64 : Between test 32768 33280 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 64 by omega]
  exact part64 i lo hi

private theorem section65 : Between test 33280 33792 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 65 by omega]
  exact part65 i lo hi

private theorem section66 : Between test 33792 34304 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 66 by omega]
  exact part66 i lo hi

private theorem section67 : Between test 34304 34816 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 67 by omega]
  exact part67 i lo hi

private theorem section68 : Between test 34816 35328 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 68 by omega]
  exact part68 i lo hi

private theorem section69 : Between test 35328 35840 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 69 by omega]
  exact part69 i lo hi

private theorem section70 : Between test 35840 36352 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 70 by omega]
  exact part70 i lo hi

private theorem section71 : Between test 36352 36864 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 71 by omega]
  exact part71 i lo hi

private theorem section72 : Between test 36864 37289 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 72 by omega]
  exact part72 i lo hi

theorem verified : Between test 0 ntab11 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join (Between.join section0 section1) (Between.join section2 section3)) (Between.join (Between.join section4 section5) (Between.join section6 (Between.join section7 section8)))) (Between.join (Between.join (Between.join section9 section10) (Between.join section11 section12)) (Between.join (Between.join section13 section14) (Between.join section15 (Between.join section16 section17))))) (Between.join (Between.join (Between.join (Between.join section18 section19) (Between.join section20 section21)) (Between.join (Between.join section22 section23) (Between.join section24 (Between.join section25 section26)))) (Between.join (Between.join (Between.join section27 section28) (Between.join section29 section30)) (Between.join (Between.join section31 section32) (Between.join section33 (Between.join section34 section35)))))) (Between.join (Between.join (Between.join (Between.join (Between.join section36 section37) (Between.join section38 section39)) (Between.join (Between.join section40 section41) (Between.join section42 (Between.join section43 section44)))) (Between.join (Between.join (Between.join section45 section46) (Between.join section47 section48)) (Between.join (Between.join section49 section50) (Between.join section51 (Between.join section52 section53))))) (Between.join (Between.join (Between.join (Between.join section54 section55) (Between.join section56 section57)) (Between.join (Between.join section58 section59) (Between.join section60 (Between.join section61 section62)))) (Between.join (Between.join (Between.join section63 section64) (Between.join section65 (Between.join section66 section67))) (Between.join (Between.join section68 section69) (Between.join section70 (Between.join section71 section72)))))))

end LinePackings.Certificates.GeometryTables.Order11
