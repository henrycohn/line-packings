module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face Gram exclusions for 12 lines

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12Faces
open Census Census.PackedDisk RankThreeGram

def case6847 : FaceCase 12 Order12.bounds tab12 where
  index := 6847
  code := ⟨"12 bcd,ade,afg,aghib,bjf,ceHk,ckd,dFli,dhj,eil,fLg,hKj",12,0x910000050010100404021001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x8940c25,0x78cd235,0x651444,0x5d5a54,0x72d33bd1868,0x41c63,0x6d6d2429e78,0x3e273,0xa5dea4,0x75aab4,0x84ace4,0xbce2f4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12], 1⟩,
    .sector ⟨4, [10, 12, 0], 1⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 1⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 3⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 1⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 2⟩,
    .sector ⟨12, [20, 6, 4], 1⟩,
    .sector ⟨14, [6, 11, 22, 16], 1⟩,
    .sector ⟨14, [11, 22, 16, 6], 2⟩]
  tree := .box (.close 10 0xa35050a6508660a5867565a2a0525086a2656587)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case6848 : FaceCase 12 Order12.bounds tab12 where
  index := 6848
  code := ⟨"12 bcd,ade,afg,aghib,bjf,ceHk,ckd,dFli,dhlj,eil,fLg,hKji",12,0x950000050010100404021001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x8940c25,0x78cd235,0x651444,0x5d5a54,0x72d33bd1868,0x41c63,0x6d6d2429e78,0x3e273,0xa5dea4,0x75aab4,0x42ce3,0x5e2f3,0x4ad03,0x5e713]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [6, 8, 0], 1⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 1⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 2⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 3⟩,
    .sector ⟨6, [14, 16, 2, 0, 12], 2⟩,
    .sector ⟨8, [2, 18, 10], 2⟩,
    .sector ⟨8, [18, 10, 2], 1⟩,
    .sector ⟨10, [8, 15, 20, 4], 2⟩,
    .sector ⟨12, [20, 6, 4], 1⟩,
    .sector ⟨14, [6, 11, 22, 16], 1⟩,
    .sector ⟨14, [11, 22, 16, 6], 2⟩,
    .sector ⟨16, [6, 14, 22, 18], 3⟩,
    .sector ⟨20, [10, 23, 12], 2⟩,
    .sector ⟨20, [23, 12, 10], 1⟩,
    .fan ⟨16,6,14,22⟩,
    .fan ⟨22,18,16,14⟩]
  tree := .box (.close 20 0x937676959675976595b376939673b56193b896b793b753b76587b576967553a4b673b173b1635163)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case6906 : FaceCase 12 Order12.bounds tab12 where
  index := 6906
  code := ⟨"12 bcd,ade,afg,aghib,bjf,cejkH,cld,dlF,dkj,eikf,fjiL,gKh",12,0x814001410010500004021001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x8940c25,0x78cd235,0x65ab13bd448,0x5b8d0a5da58,0x759864,0x6dde74,0x2a483,0x4d693,0x524a3,0x7de8a4,0xad9cb4,0x4eab3,0x4a903,0x56713]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [12, 14, 16, 2, 0], 1⟩,
    .sector ⟨10, [4, 8, 18, 20, 15], 4⟩]
  tree := .box (.close 1 0x7062)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case6971 : FaceCase 12 Order12.bounds tab12 where
  index := 6971
  code := ⟨"12 bcd,ade,afg,aghib,bjf,ceklI,cJhd,dgL,dLF,eGk,fjl,fkHI",12,0x4a1001010002100084041001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x449a55c0c28,0x3c54464d238,0x39863,0x85dc64,0x35e73,0x7da274,0x552484,0x9d5694,0x5a8a3,0x46ca3,0x5e0b3,0x56eb3,0xebd66c5,0x12a59ed5]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [10, 12, 0], 1⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 2⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 2⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 3⟩,
    .sector ⟨6, [14, 16, 2, 0, 12], 2⟩,
    .sector ⟨10, [4, 8, 20, 22, 17], 1⟩,
    .sector ⟨10, [8, 20, 22, 17, 4], 2⟩,
    .sector ⟨10, [8, 20, 22, 17, 4], 3⟩,
    .sector ⟨12, [4, 19, 14, 6], 2⟩,
    .sector ⟨14, [12, 23, 6], 1⟩,
    .sector ⟨18, [8, 13, 20], 1⟩]
  tree := .box (.close 4 0x86b4b65464212170)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case6972 : FaceCase 12 Order12.bounds tab12 where
  index := 6972
  code := ⟨"12 bcd,ade,afg,aghib,bjf,ceklI,cJhd,dgLi,dhLF,eGk,fjl,fkHI",12,0x4a1001010002100484041001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x449a55c0c28,0x3c54464d238,0x39863,0x41c63,0x35e73,0x3e273,0x552484,0x9d5694,0x5a8a3,0x46ca3,0x5e0b3,0x56eb3,0xebd66c5,0x12a59ed5,0x42ee3,0x5a2f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨10, [4, 8, 20, 22, 17], 1⟩,
    .sector ⟨10, [4, 8, 20, 22, 17], 4⟩,
    .sector ⟨10, [8, 20, 22, 17, 4], 3⟩,
    .sector ⟨18, [8, 13, 20], 1⟩,
    .fan ⟨14,16,6,12⟩]
  tree := .box (.close 1 0x8462)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case7532 : FaceCase 12 Order12.bounds tab12 where
  index := 7532
  code := ⟨"12 bcd,ade,afg,aghib,bjkf,cek,cld,dlJ,dJK,eHI,eIlf,gkh",12,0x414000814028100004001001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x449f7ac0c28,0x3c69674d238,0xcb51445,0xbadda55,0x759864,0x84dc64,0x6dde74,0x7ca274,0xa46484,0x2a883,0x55693,0x9c2a94]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [0, 12, 14, 16, 2], 2⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 3⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 3⟩,
    .sector ⟨6, [14, 16, 2, 0, 12], 1⟩,
    .sector ⟨6, [14, 16, 2, 0, 12], 2⟩,
    .sector ⟨6, [16, 2, 0, 12, 14], 1⟩,
    .sector ⟨8, [2, 18, 20, 10], 1⟩,
    .sector ⟨8, [2, 18, 20, 10], 2⟩,
    .sector ⟨16, [6, 19, 21], 2⟩,
    .sector ⟨22, [12, 20, 14], 1⟩,
    .sector ⟨22, [12, 20, 14], 2⟩,
    .sector ⟨22, [20, 14, 12], 1⟩]
  tree := .box (.close 7 0x80a1a071a761a798a073a981a631)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case7534 : FaceCase 12 Order12.bounds tab12 where
  index := 7534
  code := ⟨"12 bcd,ade,afg,aghib,bjkf,cek,clhd,dglJ,dJK,eHI,eIlf,gkh",12,0x414000814028100004041001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x449f7ac0c28,0x3c69674d238,0xcb51445,0xbadda55,0x39863,0x84dc64,0x35e73,0x7ca274,0xa46484,0x2a883,0x55693,0x9c2a94,0x3acc3,0x5ded3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [0, 12, 14, 16, 2], 2⟩,
    .sector ⟨6, [14, 16, 2, 0, 12], 1⟩,
    .sector ⟨6, [14, 16, 2, 0, 12], 2⟩,
    .sector ⟨6, [16, 2, 0, 12, 14], 1⟩,
    .sector ⟨8, [2, 18, 20, 10], 2⟩,
    .sector ⟨10, [4, 8, 20], 2⟩,
    .sector ⟨12, [4, 22, 14, 6], 2⟩,
    .sector ⟨22, [20, 14, 12], 1⟩]
  tree := .box (.close 3 0xa871a7212170)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case7551 : FaceCase 12 Order12.bounds tab12 where
  index := 7551
  code := ⟨"12 bcd,ade,afg,aghib,bjkf,cekI,cJhd,dgJl,dKF,eGHL,eLIf,hJK",12,0xa1000081400a100084041001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x449a55c0c28,0x3c54464d238,0x39863,0x10ad9c65,0x35e73,0xfbd2275,0xa5e484,0x2a883,0x55693,0x9daa94,0x468a3,0x560b3,0x3a6c3,0x49ed3,0x5a6e3,0x4aef3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 2⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 3⟩,
    .sector ⟨6, [14, 16, 2, 0, 12], 1⟩,
    .sector ⟨6, [14, 16, 2, 0, 12], 2⟩,
    .sector ⟨6, [16, 2, 0, 12, 14], 1⟩,
    .sector ⟨8, [2, 18, 20, 10], 2⟩,
    .sector ⟨10, [4, 8, 20, 17], 2⟩,
    .sector ⟨12, [4, 19, 14, 6], 2⟩,
    .fan ⟨20,17,10,8⟩]
  tree := .box (.close 6 0x1084817371a2a27172612170)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case7564 : FaceCase 12 Order12.bounds tab12 where
  index := 7564
  code := ⟨"12 bcd,ade,afg,aghib,bjkf,cekI,cJhd,dgli,dhlF,eGk,ejLf,hKi",12,0x850001014002100484041001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x449a55c0c28,0x3c54464d238,0x39863,0x41c63,0x35e73,0x3e273,0x52483,0x2a883,0x55693,0x4ea93,0x8de8a4,0xada0b4,0xeb566c5,0x12a5ded5,0x42ce3,0x5e2f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨10, [8, 20, 17, 4], 2⟩,
    .sector ⟨14, [12, 22, 16, 6], 1⟩,
    .sector ⟨18, [8, 13, 20], 1⟩,
    .sector ⟨20, [8, 18, 23, 10], 2⟩,
    .fan ⟨14,16,6,12⟩,
    .fan ⟨16,6,14,22⟩]
  tree := .box (.close 2 0xb684b683)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case7580 : FaceCase 12 Order12.bounds tab12 where
  index := 7580
  code := ⟨"12 bcd,ade,afg,aghib,bjkf,cekl,chd,dglJ,dJK,eHI,eIlf,fkh",12,0x411000814028100004041001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x449f7ac0c28,0x3c69674d238,0xc759445,0xbbbda55,0x39863,0x84dc64,0x35e73,0x7ca274,0xa46484,0x2a883,0x55693,0x9c2a94,0x5a8a3,0x56eb3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 2⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 3⟩,
    .sector ⟨6, [14, 16, 2, 0, 12], 1⟩,
    .sector ⟨6, [14, 16, 2, 0, 12], 2⟩,
    .sector ⟨6, [16, 2, 0, 12, 14], 1⟩,
    .sector ⟨8, [2, 18, 20, 10], 2⟩,
    .sector ⟨10, [4, 8, 20, 22], 2⟩,
    .sector ⟨12, [4, 14, 6], 1⟩,
    .sector ⟨22, [20, 14, 10], 1⟩]
  tree := .box (.close 6 0x732072103276217672a1a781)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case7584 : FaceCase 12 Order12.bounds tab12 where
  index := 7584
  code := ⟨"12 bcd,ade,afg,aghib,bjkf,ceklI,cJhd,dgL,dLF,eGk,ejlf,fkHI",12,0x4a1001014002100084041001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x449a55c0c28,0x3c54464d238,0x39863,0x85dc64,0x35e73,0x7da274,0x52483,0x2a883,0x55693,0x4ea93,0x5a8a3,0x46ca3,0x5e0b3,0x56eb3,0xebd66c5,0x12a59ed5]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 2⟩,
    .sector ⟨6, [14, 16, 2, 0, 12], 2⟩,
    .sector ⟨6, [16, 2, 0, 12, 14], 1⟩,
    .sector ⟨8, [2, 18, 20, 10], 2⟩,
    .sector ⟨8, [2, 18, 20, 10], 3⟩,
    .sector ⟨10, [4, 8, 20, 22, 17], 2⟩,
    .sector ⟨10, [8, 20, 22, 17, 4], 3⟩,
    .sector ⟨12, [4, 19, 14, 6], 2⟩,
    .sector ⟨22, [10, 20, 15, 17], 2⟩]
  tree := .box (.close 5 0x51a45184a17251722170)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case7585 : FaceCase 12 Order12.bounds tab12 where
  index := 7585
  code := ⟨"12 bcd,ade,afg,aghib,bjkf,ceklI,cJhd,dgLi,dhF,eGk,ejlf,fkH",12,0x421001014002100484041001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x449a55c0c28,0x3c54464d238,0x39863,0x41c63,0x35e73,0x3e273,0x52483,0x2a883,0x55693,0x4ea93,0x5a8a3,0x8beca4,0xbba0b4,0x56eb3,0xebd66c5,0x12a59ed5]⟩
  orientation := .unsigned
  cuts := [.sector ⟨10, [4, 8, 20, 22, 17], 1⟩,
    .sector ⟨10, [4, 8, 20, 22, 17], 4⟩,
    .sector ⟨10, [8, 20, 22, 17, 4], 3⟩,
    .sector ⟨18, [8, 13, 20], 1⟩,
    .fan ⟨14,16,6,12⟩]
  tree := .box (.close 1 0x8462)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

end LinePackings.DirectSubgraphs.Order12Faces
