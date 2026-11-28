module

public import LinePackings.Certificates.GeometryTables.Order10.Part000
public import LinePackings.Certificates.GeometryTables.Order10.Part001
public import LinePackings.Certificates.GeometryTables.Order10.Part002
public import LinePackings.Certificates.GeometryTables.Order10.Part003
public import LinePackings.Certificates.GeometryTables.Order10.Part004
public import LinePackings.Certificates.GeometryTables.Order10.Part005
public import LinePackings.Certificates.GeometryTables.Order10.Part006
public import LinePackings.Certificates.GeometryTables.Order10.Part007
public import LinePackings.Certificates.GeometryTables.Order10.Part008
public import LinePackings.Certificates.GeometryTables.Order10.Part009
public import LinePackings.Certificates.GeometryTables.Order10.Part010
public import LinePackings.Certificates.GeometryTables.Order10.Part011
public import LinePackings.Certificates.GeometryTables.Order10.Part012
public import LinePackings.Certificates.GeometryTables.Order10.Part013
public import LinePackings.Certificates.GeometryTables.Order10.Part014
public import LinePackings.Certificates.GeometryTables.Order10.Part015
public import LinePackings.Certificates.GeometryTables.Order10.Part016
public import LinePackings.Certificates.GeometryTables.Order10.Part017
public import LinePackings.Certificates.GeometryTables.Order10.Part018
public import LinePackings.Certificates.GeometryTables.Order10.Part019
public import LinePackings.Certificates.GeometryTables.Order10.Part020
public import LinePackings.Certificates.GeometryTables.Order10.Part021
public import LinePackings.Certificates.GeometryTables.Order10.Part022
public import LinePackings.Certificates.GeometryTables.Order10.Part023
public import LinePackings.Certificates.GeometryTables.Order10.Part024
public import LinePackings.Certificates.GeometryTables.Order10.Part025
public import LinePackings.Certificates.GeometryTables.Order10.Part026

/-! # Every requested 10-line row has its geometric checks

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order10
open Census.PackedDisk

def parts : Array (Array ℕ) := #[modes0, modes1, modes2, modes3, modes4, modes5, modes6, modes7, modes8, modes9, modes10, modes11, modes12, modes13, modes14, modes15, modes16, modes17, modes18, modes19, modes20, modes21, modes22, modes23, modes24, modes25, modes26]

def mode (i : ℕ) := codeAt (parts[i / 512]?.getD #[]) (i % 512)

noncomputable def test (i : ℕ) := checkCode (N := 10) (by decide) (entry tab10 i) (mode i)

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

private theorem section26 : Between test 13312 13473 := by
  intro i lo hi
  unfold test mode
  rw [show i / 512 = 26 by omega]
  exact part26 i lo hi

theorem verified : Between test 0 ntab10 :=
  (Between.join (Between.join (Between.join (Between.join section0 (Between.join section1 section2)) (Between.join section3 (Between.join section4 section5))) (Between.join (Between.join section6 (Between.join section7 section8)) (Between.join (Between.join section9 section10) (Between.join section11 section12)))) (Between.join (Between.join (Between.join section13 (Between.join section14 section15)) (Between.join (Between.join section16 section17) (Between.join section18 section19))) (Between.join (Between.join section20 (Between.join section21 section22)) (Between.join (Between.join section23 section24) (Between.join section25 section26)))))

end LinePackings.Certificates.GeometryTables.Order10
