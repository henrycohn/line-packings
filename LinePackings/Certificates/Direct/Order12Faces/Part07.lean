module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face Gram exclusions for 12 lines

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12Faces
open Census Census.PackedDisk RankThreeGram

def case10772 : FaceCase 12 Order12.bounds tab12 where
  index := 10772
  code := ⟨"12 bcd,ade,afg,ahib,bijkf,ceH,cHlK,dFGL,dje,eiLk,ejG,gHJ",12,0x2240010840101000140a1000411004145,[0x4520405,0x33969ab0808,0x8c03,0x1c613,0x34aca15,0x2b68853ce18,0x440c24,0x3c5234,0x63d444,0x5b9a54,0x1095dc65,0xfb4e275,0x4a083,0x52483,0x46693,0x4ea93,0x59ec3,0xacecc4,0xbca8d4,0x3aed3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 16, 2, 0], 1⟩,
    .sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨8, [2, 16, 18, 20, 10], 1⟩,
    .sector ⟨8, [2, 16, 18, 20, 10], 2⟩,
    .sector ⟨8, [2, 16, 18, 20, 10], 3⟩,
    .sector ⟨10, [8, 15, 4], 1⟩,
    .sector ⟨12, [15, 22, 21, 4], 2⟩,
    .sector ⟨16, [6, 18, 8], 2⟩,
    .sector ⟨22, [15, 19, 12], 1⟩,
    .fan ⟨18,20,8,16⟩]
  tree := .box (.close 5 0xa874748387a1a7919741)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case10773 : FaceCase 12 Order12.bounds tab12 where
  index := 10773
  code := ⟨"12 bcd,ade,afg,ahib,bijkf,ceH,cHlK,dFGL,dje,eiLk,ejLG,gHJK",12,0xa240010840101000140a1000411004145,[0x4520405,0x33969ab0808,0x8c03,0x1c613,0x34aca15,0x2b68853ce18,0x440c24,0x3c5234,0x63d444,0x5b9a54,0x1095dc65,0xfb4e275,0x4a083,0x52483,0x46693,0x4ea93,0x59ec3,0x56cc3,0x5e8d3,0x3aed3,0x52f23,0x5ab33]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨8, [2, 16, 18, 20, 10], 2⟩,
    .sector ⟨8, [2, 16, 18, 20, 10], 3⟩,
    .sector ⟨10, [8, 15, 4], 1⟩,
    .sector ⟨22, [15, 19, 21, 12], 1⟩,
    .fan ⟨22,21,12,15⟩]
  tree := .box (.close 2 0xa7919741)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case10820 : FaceCase 12 Order12.bounds tab12 where
  index := 10820
  code := ⟨"12 bcd,ade,afg,ahib,bijkf,cek,clHI,dJG,dGe,eHlk,ejlf,gkj",12,0x504001014008100214081000411004145,[0x4520405,0x33a698b0808,0x8c03,0x1c613,0x34aca15,0x2b60893ce18,0x440c24,0x3c5234,0xcb51445,0xbadda55,0x835c64,0x7b2274,0x52483,0x2a883,0x55693,0x4ea93,0x7cacc4,0xbcdcd4,0x52d23,0x5eb33]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 16, 2, 0], 1⟩,
    .sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨8, [2, 16, 18, 20, 10], 1⟩,
    .sector ⟨8, [2, 16, 18, 20, 10], 3⟩,
    .sector ⟨8, [16, 18, 20, 10, 2], 1⟩,
    .sector ⟨8, [16, 18, 20, 10, 2], 2⟩,
    .sector ⟨18, [15, 22, 20, 8], 2⟩]
  tree := .box (.close 2 0x908787a1)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case10821 : FaceCase 12 Order12.bounds tab12 where
  index := 10821
  code := ⟨"12 bcd,ade,afg,ahib,bijkf,cek,clHI,dJLG,dGe,eHk,ejlf,gkH",12,0x424001014008100214081000411004145,[0x4520405,0x33a698b0808,0x8c03,0x1c613,0x34aca15,0x2b60893ce18,0x440c24,0x3c5234,0xcb51445,0xbadda55,0x835c64,0x7b2274,0x52483,0x2a883,0x55693,0x4ea93,0x3ecc3,0x5dcd3,0xbd66e4,0x952cf4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨8, [2, 16, 18, 20, 10], 1⟩,
    .sector ⟨8, [2, 16, 18, 20, 10], 2⟩,
    .sector ⟨8, [2, 16, 18, 20, 10], 3⟩,
    .sector ⟨8, [16, 18, 20, 10, 2], 1⟩,
    .sector ⟨12, [22, 15, 17, 4], 2⟩,
    .sector ⟨14, [6, 19, 23, 13], 2⟩,
    .sector ⟨14, [19, 23, 13, 6], 1⟩,
    .sector ⟨20, [8, 18, 22, 10], 2⟩]
  tree := .box (.close 6 0x91baa1b4b1a4b984b183b173)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case10822 : FaceCase 12 Order12.bounds tab12 where
  index := 10822
  code := ⟨"12 bcd,ade,afg,ahib,bijkf,cek,clHI,dJLG,dGe,eHl,elf,gkjH",12,0x524000014008100214081000411004145,[0x4520405,0x33a698b0808,0x8c03,0x1c613,0x34aca15,0x2b60893ce18,0x440c24,0x3c5234,0xcb51445,0xbadda55,0x835c64,0x7b2274,0xa5a484,0x2a883,0x55693,0x9dea94,0x3ecc3,0x5dcd3,0x5e6e3,0x4acf3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 16, 2, 0], 1⟩,
    .sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨8, [2, 16, 18, 20, 10], 1⟩,
    .sector ⟨8, [2, 16, 18, 20, 10], 3⟩,
    .sector ⟨8, [16, 18, 20, 10, 2], 1⟩,
    .sector ⟨8, [16, 18, 20, 10, 2], 2⟩,
    .sector ⟨22, [20, 18, 15, 12], 2⟩,
    .fan ⟨22,18,15,12⟩]
  tree := .box (.close 2 0x987687a1)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case10823 : FaceCase 12 Order12.bounds tab12 where
  index := 10823
  code := ⟨"12 bcd,ade,afg,ahib,bijkf,cek,clHI,dJLG,dGe,eHlk,ejlf,gkjH",12,0x524001014008100214081000411004145,[0x4520405,0x33a698b0808,0x8c03,0x1c613,0x34aca15,0x2b60893ce18,0x440c24,0x3c5234,0xcb51445,0xbadda55,0x835c64,0x7b2274,0x52483,0x2a883,0x55693,0x4ea93,0x3ecc3,0x5dcd3,0x5e6e3,0x4acf3,0x52d23,0x5eb33]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨8, [2, 16, 18, 20, 10], 1⟩,
    .sector ⟨8, [2, 16, 18, 20, 10], 2⟩,
    .sector ⟨12, [22, 15, 17, 4], 2⟩,
    .sector ⟨14, [6, 19, 23, 13], 2⟩,
    .fan ⟨20,8,18,22⟩]
  tree := .box (.close 4 0xb194b184b183b173)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case12324 : FaceCase 12 Order12.bounds tab12 where
  index := 12324
  code := ⟨"12 bcd,ade,afg,ahib,bjkG,cIl,clKEh,dgi,dhFj,eik,ejLG,fKg",12,0x805001084010100484041008401004145,[0x22a2f6a0408,0x6730805,0x8c03,0x1c613,0x1a58e82ca18,0x56bce15,0x8940c25,0x78cd235,0x659444,0x5dda54,0x41c63,0x3e273,0x52483,0x36883,0x55893,0x4ea93,0x16ace2a5,0x10952eb5,0x56cc3,0x5e8d3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨10, [4, 17, 22], 1⟩,
    .sector ⟨12, [4, 22, 21, 9, 14], 1⟩,
    .sector ⟨12, [4, 22, 21, 9, 14], 3⟩,
    .sector ⟨12, [4, 22, 21, 9, 14], 4⟩,
    .sector ⟨16, [14, 11, 18, 6], 2⟩,
    .sector ⟨20, [18, 23, 13, 8], 1⟩,
    .fan ⟨20,23,13,8⟩,
    .fan ⟨20,13,8,18⟩]
  tree := .box (.close 4 0x928792b6b9649264)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case13636 : FaceCase 12 Order12.bounds tab12 where
  index := 13636
  code := ⟨"12 bcd,ade,afg,ahijb,bjGk,cHIl,clJEK,dKFi,dhFL,dGe,eGH,fIg",12,0x85000284002140484021008401004145,[0x114fa20407,0xceab0806,0x8c03,0x1c613,0xd3572ca17,0xada3ce16,0x448c24,0x3cd234,0x659444,0x5dda54,0x41c63,0x126de065,0x3e273,0x11b32675,0x51a83,0x36483,0x4d893,0x32a93,0x45ea3,0x5a2a3,0x3a0b3,0x42eb3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [0, 6, 8], 2⟩,
    .sector ⟨4, [10, 12, 0], 1⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 1⟩,
    .sector ⟨10, [4, 15, 17, 22], 1⟩,
    .sector ⟨12, [4, 22, 19, 9, 21], 1⟩,
    .sector ⟨12, [4, 22, 19, 9, 21], 3⟩,
    .sector ⟨12, [22, 19, 9, 21, 4], 2⟩,
    .sector ⟨16, [6, 14, 11, 23], 3⟩,
    .sector ⟨18, [6, 13, 8], 1⟩,
    .sector ⟨20, [8, 13, 15], 2⟩,
    .sector ⟨20, [13, 15, 8], 1⟩,
    .fan ⟨16,6,14,11⟩,
    .fan ⟨16,14,11,23⟩]
  tree := .box (.close 6 0x327632b5b37572b476537420)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case13707 : FaceCase 12 Order12.bounds tab12 where
  index := 13707
  code := ⟨"12 bcd,ade,afg,ahijb,bjGk,ckHIl,clJE,dKFi,dhFL,dGe,eHf,fIg",12,0x85000214002140484021008401004145,[0x8aa20406,0x19d54b0807,0x8c03,0x1c613,0x69aaca16,0x15a8a3ce17,0x448c24,0x3cd234,0x659444,0x5dda54,0x41c63,0x126de065,0x3e273,0x11b32675,0x36483,0x4d893,0x45ea3,0x5a2a3,0x3e8a3,0x55cb3,0x3a0b3,0x42eb3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 2⟩,
    .sector ⟨6, [16, 18, 2, 0, 14], 1⟩,
    .sector ⟨8, [18, 13, 20, 2], 2⟩,
    .sector ⟨8, [13, 20, 2, 18], 1⟩,
    .sector ⟨10, [4, 20, 15, 17, 22], 1⟩,
    .sector ⟨10, [4, 20, 15, 17, 22], 2⟩,
    .sector ⟨10, [4, 20, 15, 17, 22], 3⟩,
    .sector ⟨12, [4, 22, 19, 9], 2⟩,
    .sector ⟨14, [6, 21, 11, 16], 1⟩,
    .sector ⟨18, [6, 13, 8], 1⟩,
    .sector ⟨22, [17, 12, 10], 1⟩,
    .fan ⟨14,21,11,16⟩,
    .fan ⟨14,11,16,6⟩]
  tree := .box (.close 8 0x32a632a5a295a3859573a68295829872)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case13955 : FaceCase 12 Order12.bounds tab12 where
  index := 13955
  code := ⟨"12 bcd,ade,afg,ahijb,bjkGl,cHIK,cKEL,dLFi,dhFj,die,eFG,eGH",12,0x284000a4010140484021008401004145,[0x114fb20407,0xcebb0806,0x8c03,0x1c613,0xd3772ca17,0xadb3ce16,0x448c24,0x3cd234,0x655444,0x5d1a54,0x41c63,0x4a063,0x3e273,0x46673,0x59a83,0x145c2485,0x36883,0x55893,0x138aaa95,0x32e93,0x45ea3,0x3a0b3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 1⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 2⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 3⟩,
    .sector ⟨6, [16, 18, 2, 0, 14], 2⟩,
    .sector ⟨8, [2, 18, 20, 13, 22], 1⟩,
    .sector ⟨8, [2, 18, 20, 13, 22], 3⟩,
    .sector ⟨8, [2, 18, 20, 13, 22], 4⟩,
    .sector ⟨8, [18, 20, 13, 22, 2], 2⟩,
    .sector ⟨10, [4, 15, 17, 21], 1⟩,
    .sector ⟨10, [4, 15, 17, 21], 2⟩,
    .sector ⟨12, [4, 21, 9, 23], 2⟩,
    .sector ⟨12, [4, 21, 9, 23], 3⟩,
    .sector ⟨16, [11, 18, 6, 14], 1⟩,
    .sector ⟨20, [8, 11, 13], 1⟩,
    .sector ⟨22, [13, 15, 8], 1⟩,
    .fan ⟨16,6,14,11⟩,
    .fan ⟨16,18,6,14⟩]
  tree := .box (.close 8 0x21b72187719676959583957365427280)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case13982 : FaceCase 12 Order12.bounds tab12 where
  index := 13982
  code := ⟨"12 bcd,ade,afg,ahijb,bjkf,ceH,cHK,dFGli,dhlj,die,elG,hki",12,0x4500000840101404040a1000411004145,[0x4520405,0x33969ab0808,0x8c03,0x1c613,0x34aca15,0x2b68853ce18,0x448c24,0x3cd234,0x63d444,0x5b9a54,0x41c63,0x4a063,0x3e273,0x46673,0x14b42485,0x138dea95,0xaddec4,0x75a8d4,0x42ce3,0x5e2f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12], 1⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 3⟩,
    .sector ⟨8, [18, 20, 10, 2], 2⟩,
    .sector ⟨14, [6, 11, 13, 22, 16], 1⟩]
  tree := .box (.close 1 0x9053)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case13984 : FaceCase 12 Order12.bounds tab12 where
  index := 13984
  code := ⟨"12 bcd,ade,afg,ahijb,bjkf,ceH,cHlK,dFGL,dLj,die,eLG,gHIK",12,0x8a40000840101400040a1000411004145,[0x4520405,0x33969ab0808,0x8c03,0x1c613,0x34aca15,0x2b68853ce18,0x448c24,0x3cd234,0x63d444,0x5b9a54,0x85dc64,0x4a063,0x7da274,0x46673,0x14bc2485,0x138daa95,0x59ec3,0x56cc3,0x5e8d3,0x3aed3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12], 1⟩,
    .sector ⟨4, [0, 10, 12], 2⟩,
    .sector ⟨4, [10, 12, 0], 1⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 3⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 2⟩,
    .sector ⟨8, [18, 20, 10, 2], 2⟩,
    .sector ⟨14, [6, 11, 13, 23], 1⟩,
    .sector ⟨14, [6, 11, 13, 23], 2⟩,
    .sector ⟨20, [8, 23, 13], 2⟩,
    .sector ⟨22, [12, 15, 17, 21], 2⟩]
  tree := .box (.close 7 0x9065659496546093509396839673)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

end LinePackings.DirectSubgraphs.Order12Faces
